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

def q11EdgeS005G033082F04U : Rat := ((874610461539536499043309 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082F04LogArgument : Rat := ((770007434169054926599774923210808573472257669481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082F04AtanArgument : Rat := ((874610461539536499043309 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082F04U_exact : q11EdgeS005G033082X + frequencyEdge 4 = q11EdgeS005G033082F04U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 2 + (9 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (874610461539536499043309 : Int) * 198130364968397742205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X + frequencyEdge 4) = N3.frac (874610461539536499043309) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082F04U = N3.frac (874610461539536499043309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (874610461539536499043309 : Int) * 198130364968397742205000 = (874610461539536499043309 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X + frequencyEdge 4) = q11EdgeS005G033082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082F04LogArgument_exact : q11EdgeS005G033082F04U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082F04LogArgument := by
  have hBridge1 : q11EdgeS005G033082F04U = N3.frac (874610461539536499043309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (874610461539536499043309 : Int) * (874610461539536499043309 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (764943459434401053600288720710808573472257669481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04U * q11EdgeS005G033082F04U) = N3.frac (764943459434401053600288720710808573472257669481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04U ^ 2) = (q11EdgeS005G033082F04U * q11EdgeS005G033082F04U) := pow_two q11EdgeS005G033082F04U
  have hBridge8 : (q11EdgeS005G033082F04U ^ 2) = N3.frac (764943459434401053600288720710808573472257669481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * (14232321995590000000 : Int) * (1570225660900419650300152493909665530481 : Int) = (202558989386154919979448100000000000000 : Int) * 39626072993679548441 * 39626072993679548441 := by decide +kernel
  have hBridge14 : (q11EdgeS005G033082Y * q11EdgeS005G033082Y) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G033082Y ^ 2) = (q11EdgeS005G033082Y * q11EdgeS005G033082Y) := pow_two q11EdgeS005G033082Y
  have hBridge16 : (q11EdgeS005G033082Y ^ 2) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := hBridge15.trans hBridge14
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((764943459434401053600288720710808573472257669481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (770007434169054926599774923210808573472257669481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082F04U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (770007434169054926599774923210808573472257669481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082F04LogArgument = N3.frac (770007434169054926599774923210808573472257669481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (770007434169054926599774923210808573472257669481 : Int) * 39255641522510491257503812347741638262025000000 = (770007434169054926599774923210808573472257669481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082F04U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082F04AtanArgument_exact : q11EdgeS005G033082F04U / q11EdgeS005G033082Y = q11EdgeS005G033082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G033082F04U = N3.frac (874610461539536499043309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (874610461539536499043309 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (874610461539536499043309 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04U / q11EdgeS005G033082Y) = N3.frac (874610461539536499043309) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082F04AtanArgument = N3.frac (874610461539536499043309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (874610461539536499043309 : Int) * 71161609977950000000000 = (874610461539536499043309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F04U / q11EdgeS005G033082Y) = q11EdgeS005G033082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082F04LogK : Int := 4
def q11EdgeS005G033082F04LogDown : Rat := ((1347946585679 : Rat) / 1099511627776)
def q11EdgeS005G033082F04LogUp : Rat := ((84246661605 : Rat) / 68719476736)
def q11EdgeS005G033082F04LogY : Rat := ((248434957903 : Rat) / 2447458213455)
theorem q11EdgeS005G033082F04LogK_exact : logRed q11EdgeS005G033082F04LogArgument = q11EdgeS005G033082F04LogK := by
  have hBridge1 : q11EdgeS005G033082F04LogArgument = N3.frac (770007434169054926599774923210808573472257669481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5242771601724207937042670900099518009125768921 : Int) * 770007434169054926599774923210808573472257669481 + (-102838036837663421407097716124799596357660414624 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082F04LogArgument.num = (770007434169054926599774923210808573472257669481 : Int) ∧ q11EdgeS005G033082F04LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (5242771601724207937042670900099518009125768921) (-102838036837663421407097716124799596357660414624) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 159 ≤ 770007434169054926599774923210808573472257669481 := by decide +kernel
  have hInt6 : (770007434169054926599774923210808573472257669481 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 770007434169054926599774923210808573472257669481 = 159 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1256180528720335720240121995127732424384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (770007434169054926599774923210808573472257669481 : Int) * 1 * (1256180528720335720240121995127732424384800000000 : Int) = (770007434169054926599774923210808573472257669481 : Int) * 39255641522510491257503812347741638262025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F04LogArgument / pow2z (5 : Int)) = N3.frac (770007434169054926599774923210808573472257669481) (1256180528720335720240121995127732424384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1256180528720335720240121995127732424384800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (770007434169054926599774923210808573472257669481 : Int) * 3 ≤ (4 : Int) * 1256180528720335720240121995127732424384800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1256180528720335720240121995127732424384800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (770007434169054926599774923210808573472257669481 : Int) * 3 < (2 : Int) * 1256180528720335720240121995127732424384800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G033082F04LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (159 : Int) - 154 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 770007434169054926599774923210808573472257669481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G033082F04LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G033082F04LogDown_exact : rdn (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK) = q11EdgeS005G033082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogArgument = N3.frac (770007434169054926599774923210808573472257669481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (628090264360167860120060997563866212192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (770007434169054926599774923210808573472257669481 : Int) * 1 * (628090264360167860120060997563866212192400000000 : Int) = (770007434169054926599774923210808573472257669481 : Int) * 39255641522510491257503812347741638262025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK) = N3.frac (770007434169054926599774923210808573472257669481) (628090264360167860120060997563866212192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628090264360167860120060997563866212192400000000 : Nat) := by decide +kernel
  have hInt17 : (1347946585679 : Int) * 628090264360167860120060997563866212192400000000 ≤ (770007434169054926599774923210808573472257669481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (770007434169054926599774923210808573472257669481 : Int) * 1099511627776 < ((1347946585679 : Int)+1) * 628090264360167860120060997563866212192400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK)) = N3.frac (1347946585679) 1099511627776 := root129_rdn_cert (1347946585679 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F04LogDown = N3.frac (1347946585679) (1099511627776) := by simp only [q11EdgeS005G033082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1347946585679 : Int) * 1099511627776 = (1347946585679 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK)) = q11EdgeS005G033082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F04LogUp_exact : rup (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK) = q11EdgeS005G033082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogArgument = N3.frac (770007434169054926599774923210808573472257669481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (628090264360167860120060997563866212192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (770007434169054926599774923210808573472257669481 : Int) * 1 * (628090264360167860120060997563866212192400000000 : Int) = (770007434169054926599774923210808573472257669481 : Int) * 39255641522510491257503812347741638262025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK) = N3.frac (770007434169054926599774923210808573472257669481) (628090264360167860120060997563866212192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628090264360167860120060997563866212192400000000 : Nat) := by decide +kernel
  have hInt17 : ((1347946585680 : Int)-1) * 628090264360167860120060997563866212192400000000 < (770007434169054926599774923210808573472257669481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (770007434169054926599774923210808573472257669481 : Int) * 1099511627776 ≤ (1347946585680 : Int) * 628090264360167860120060997563866212192400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK)) = N3.frac (1347946585680) 1099511627776 := root129_rup_cert (1347946585680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F04LogUp = N3.frac (84246661605) (68719476736) := by simp only [q11EdgeS005G033082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1347946585680 : Int) * 68719476736 = (84246661605 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082F04LogArgument / pow2z q11EdgeS005G033082F04LogK)) = q11EdgeS005G033082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F04LogY_exact : logCoordinate q11EdgeS005G033082F04LogDown = q11EdgeS005G033082F04LogY := by
  have hBridge1 : q11EdgeS005G033082F04LogDown = N3.frac (1347946585679) (1099511627776) := by simp only [q11EdgeS005G033082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1347946585679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (248434957903 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082F04LogDown - (1 : Rat)) = N3.frac (248434957903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1347946585679 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2447458213455 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F04LogDown + (1 : Rat)) = N3.frac (2447458213455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (248434957903 : Int) * 1099511627776 * (2447458213455 : Int) = (248434957903 : Int) * 1099511627776 * (2447458213455 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082F04LogDown - (1 : Rat)) / (q11EdgeS005G033082F04LogDown + (1 : Rat))) = N3.frac (248434957903) (2447458213455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082F04LogDown = ((q11EdgeS005G033082F04LogDown - (1 : Rat)) / (q11EdgeS005G033082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082F04LogDown = N3.frac (248434957903) (2447458213455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (248434957903 : Int) * 2447458213455 = (248434957903 : Int) * 2447458213455 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082F04LogDown = q11EdgeS005G033082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082F04LogH0 : Rat := ((54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788 : Rat) / 53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375)
def q11EdgeS005G033082F04LogH1 : Rat := ((3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957 : Rat) / 9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375)
def q11EdgeS005G033082F04LogH2 : Rat := ((303130763206715216957080749188891713244829429107061326413677365480166834848 : Rat) / 1504491553340145918077219796774618203030544733867513427414816779842085734375)
def q11EdgeS005G033082F04LogH3 : Rat := ((36170692349736069710699114771183393791845542937797 : Rat) / 251165036134890434589516341324569936759803645954375)
def q11EdgeS005G033082F04LogH4 : Rat := ((671172203307738709220444 : Rat) / 5990051706608340343037025)
def q11EdgeS005G033082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F04LogP1 : Rat := ((61719928308265382157409 : Rat) / 5990051706608340343037025)
def q11EdgeS005G033082F04LogP2 : Rat := ((3809349550377418478323082129757415055253593281 : Rat) / 35880719447841490655645191617795705251400520850625)
def q11EdgeS005G033082F04LogP3 : Rat := ((235112781150417236226219244556197012077768953347888754072511206768929 : Rat) / 214927364762877988296745685253516886147220676266787632487830968548869390625)
def q11EdgeS005G033082F04LogP4 : Rat := ((14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961 : Rat) / 1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625)
def q11EdgeS005G033082F04LogP5 : Rat := ((895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049 : Rat) / 7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625)
def q11EdgeS005G033082F04LogP6 : Rat := ((55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041 : Rat) / 46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625)
theorem q11EdgeS005G033082F04LogH6_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 6 0 = q11EdgeS005G033082F04LogH6 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082F04LogH5_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 5 1 = q11EdgeS005G033082F04LogH5 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61719928308265382157409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5990051706608340343037025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH6)) = q11EdgeS005G033082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 5 0 q11EdgeS005G033082F04LogH6 q11EdgeS005G033082F04LogH5 q11EdgeS005G033082F04LogH6_exact hBridge32
theorem q11EdgeS005G033082F04LogH4_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 4 2 = q11EdgeS005G033082F04LogH4 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH4 = N3.frac (671172203307738709220444) (5990051706608340343037025) := by simp only [q11EdgeS005G033082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61719928308265382157409 : Int) * (1 : Int) * (5990051706608340343037025 : Int) = (5610902573478671105219 : Int) * 5990051706608340343037025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH5) = N3.frac (5610902573478671105219) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5990051706608340343037025 + (5610902573478671105219 : Int) * 9) * (5990051706608340343037025 : Int) = (671172203307738709220444 : Int) * 9 * 5990051706608340343037025 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH5)) = N3.frac (671172203307738709220444) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (671172203307738709220444 : Int) * 5990051706608340343037025 = (671172203307738709220444 : Int) * 5990051706608340343037025 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH5)) = q11EdgeS005G033082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 4 1 q11EdgeS005G033082F04LogH5 q11EdgeS005G033082F04LogH4 q11EdgeS005G033082F04LogH5_exact hBridge32
theorem q11EdgeS005G033082F04LogH3_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 3 3 = q11EdgeS005G033082F04LogH3 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH3 = N3.frac (36170692349736069710699114771183393791845542937797) (251165036134890434589516341324569936759803645954375) := by simp only [q11EdgeS005G033082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F04LogH4 = N3.frac (671172203307738709220444) (5990051706608340343037025) := by simp only [q11EdgeS005G033082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35880719447841490655645191617795705251400520850625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61719928308265382157409 : Int) * (671172203307738709220444 : Int) * (35880719447841490655645191617795705251400520850625 : Int) = (41424700270654150721989021912526934349288869596 : Int) * 5990051706608340343037025 * 5990051706608340343037025 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH4) = N3.frac (41424700270654150721989021912526934349288869596) (35880719447841490655645191617795705251400520850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35880719447841490655645191617795705251400520850625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (251165036134890434589516341324569936759803645954375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35880719447841490655645191617795705251400520850625 + (41424700270654150721989021912526934349288869596 : Int) * 7) * (251165036134890434589516341324569936759803645954375 : Int) = (36170692349736069710699114771183393791845542937797 : Int) * 7 * 35880719447841490655645191617795705251400520850625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH4)) = N3.frac (36170692349736069710699114771183393791845542937797) (251165036134890434589516341324569936759803645954375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251165036134890434589516341324569936759803645954375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (251165036134890434589516341324569936759803645954375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36170692349736069710699114771183393791845542937797 : Int) * 251165036134890434589516341324569936759803645954375 = (36170692349736069710699114771183393791845542937797 : Int) * 251165036134890434589516341324569936759803645954375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH4)) = q11EdgeS005G033082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 3 2 q11EdgeS005G033082F04LogH4 q11EdgeS005G033082F04LogH3 q11EdgeS005G033082F04LogH4_exact hBridge32
theorem q11EdgeS005G033082F04LogH2_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 2 4 = q11EdgeS005G033082F04LogH2 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH2 = N3.frac (303130763206715216957080749188891713244829429107061326413677365480166834848) (1504491553340145918077219796774618203030544733867513427414816779842085734375) := by simp only [q11EdgeS005G033082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F04LogH3 = N3.frac (36170692349736069710699114771183393791845542937797) (251165036134890434589516341324569936759803645954375) := by simp only [q11EdgeS005G033082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (251165036134890434589516341324569936759803645954375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61719928308265382157409 : Int) * (36170692349736069710699114771183393791845542937797 : Int) * (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) = (2232452538686033341636789833968072638720482333558640930714009511749687973 : Int) * 5990051706608340343037025 * 251165036134890434589516341324569936759803645954375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH3) = N3.frac (2232452538686033341636789833968072638720482333558640930714009511749687973) (1504491553340145918077219796774618203030544733867513427414816779842085734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1504491553340145918077219796774618203030544733867513427414816779842085734375 + (2232452538686033341636789833968072638720482333558640930714009511749687973 : Int) * 5) * (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) = (303130763206715216957080749188891713244829429107061326413677365480166834848 : Int) * 5 * 1504491553340145918077219796774618203030544733867513427414816779842085734375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH3)) = N3.frac (303130763206715216957080749188891713244829429107061326413677365480166834848) (1504491553340145918077219796774618203030544733867513427414816779842085734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (303130763206715216957080749188891713244829429107061326413677365480166834848 : Int) * 1504491553340145918077219796774618203030544733867513427414816779842085734375 = (303130763206715216957080749188891713244829429107061326413677365480166834848 : Int) * 1504491553340145918077219796774618203030544733867513427414816779842085734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH3)) = q11EdgeS005G033082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 2 3 q11EdgeS005G033082F04LogH3 q11EdgeS005G033082F04LogH2 q11EdgeS005G033082F04LogH3_exact hBridge32
theorem q11EdgeS005G033082F04LogH1_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 1 5 = q11EdgeS005G033082F04LogH1 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH1 = N3.frac (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957) (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375) := by simp only [q11EdgeS005G033082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F04LogH2 = N3.frac (303130763206715216957080749188891713244829429107061326413677365480166834848) (1504491553340145918077219796774618203030544733867513427414816779842085734375) := by simp only [q11EdgeS005G033082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1504491553340145918077219796774618203030544733867513427414816779842085734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61719928308265382157409 : Int) * (303130763206715216957080749188891713244829429107061326413677365480166834848 : Int) * (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) = (18709208973148232870680524556217665280824536525894988536522199503317941898754234135017213242588832 : Int) * 5990051706608340343037025 * 1504491553340145918077219796774618203030544733867513427414816779842085734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH2) = N3.frac (18709208973148232870680524556217665280824536525894988536522199503317941898754234135017213242588832) (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 + (18709208973148232870680524556217665280824536525894988536522199503317941898754234135017213242588832 : Int) * 3) * (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) = (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957 : Int) * 3 * 9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH2)) = N3.frac (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957) (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957 : Int) * 9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 = (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957 : Int) * 9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH2)) = q11EdgeS005G033082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 1 4 q11EdgeS005G033082F04LogH2 q11EdgeS005G033082F04LogH1 q11EdgeS005G033082F04LogH2_exact hBridge32
theorem q11EdgeS005G033082F04LogH0_exact : hsum (q11EdgeS005G033082F04LogY ^ 2) 0 6 = q11EdgeS005G033082F04LogH0 := by
  have hBridge1 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge8 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F04LogH0 = N3.frac (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788) (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375) := by simp only [q11EdgeS005G033082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F04LogH1 = N3.frac (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957) (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375) := by simp only [q11EdgeS005G033082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61719928308265382157409 : Int) * (3022703274527472887044893073436997584892437685697108403772869924680848605756272602971266418222666957 : Int) * (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) = (186561029400994640681025932019861997584794828942301245422005242157017524223714236115471620436081784152305362184394357034413 : Int) * 5990051706608340343037025 * 9011982196662973962522637646642339758834839447513640245709043175532591991572555106508747614940234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH1) = N3.frac (186561029400994640681025932019861997584794828942301245422005242157017524223714236115471620436081784152305362184394357034413) (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 + (186561029400994640681025932019861997584794828942301245422005242157017524223714236115471620436081784152305362184394357034413 : Int) * 1) * (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) = (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788 : Int) * 1 * 53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH1)) = N3.frac (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788) (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788 : Int) * 53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 = (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788 : Int) * 53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F04LogY ^ 2) * q11EdgeS005G033082F04LogH1)) = q11EdgeS005G033082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 0 5 q11EdgeS005G033082F04LogH1 q11EdgeS005G033082F04LogH0 q11EdgeS005G033082F04LogH1_exact hBridge32
theorem q11EdgeS005G033082F04LogP0_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F04LogP0 := by
  have hBridge1 : q11EdgeS005G033082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082F04LogP1_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F04LogP1 := by
  have hBridge1 : q11EdgeS005G033082F04LogP1 = N3.frac (61719928308265382157409) (5990051706608340343037025) := by simp only [q11EdgeS005G033082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge10 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (61719928308265382157409 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 1 * 5990051706608340343037025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogP0 * (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61719928308265382157409 : Int) * 5990051706608340343037025 = (61719928308265382157409 : Int) * 5990051706608340343037025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F04LogP0 * (q11EdgeS005G033082F04LogY ^ 2)) = q11EdgeS005G033082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 0 q11EdgeS005G033082F04LogP0 q11EdgeS005G033082F04LogP1 q11EdgeS005G033082F04LogP0_exact hBridge19
theorem q11EdgeS005G033082F04LogP2_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F04LogP2 := by
  have hBridge1 : q11EdgeS005G033082F04LogP2 = N3.frac (3809349550377418478323082129757415055253593281) (35880719447841490655645191617795705251400520850625) := by simp only [q11EdgeS005G033082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F04LogP1 = N3.frac (61719928308265382157409) (5990051706608340343037025) := by simp only [q11EdgeS005G033082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge10 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge9.trans hBridge8
  have hInt11 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35880719447841490655645191617795705251400520850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61719928308265382157409 : Int) * (61719928308265382157409 : Int) * (35880719447841490655645191617795705251400520850625 : Int) = (3809349550377418478323082129757415055253593281 : Int) * 5990051706608340343037025 * 5990051706608340343037025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogP1 * (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (3809349550377418478323082129757415055253593281) (35880719447841490655645191617795705251400520850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35880719447841490655645191617795705251400520850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35880719447841490655645191617795705251400520850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3809349550377418478323082129757415055253593281 : Int) * 35880719447841490655645191617795705251400520850625 = (3809349550377418478323082129757415055253593281 : Int) * 35880719447841490655645191617795705251400520850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F04LogP1 * (q11EdgeS005G033082F04LogY ^ 2)) = q11EdgeS005G033082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 1 q11EdgeS005G033082F04LogP1 q11EdgeS005G033082F04LogP2 q11EdgeS005G033082F04LogP1_exact hBridge19
theorem q11EdgeS005G033082F04LogP3_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F04LogP3 := by
  have hBridge1 : q11EdgeS005G033082F04LogP3 = N3.frac (235112781150417236226219244556197012077768953347888754072511206768929) (214927364762877988296745685253516886147220676266787632487830968548869390625) := by simp only [q11EdgeS005G033082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F04LogP2 = N3.frac (3809349550377418478323082129757415055253593281) (35880719447841490655645191617795705251400520850625) := by simp only [q11EdgeS005G033082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge10 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge9.trans hBridge8
  have hInt11 : (35880719447841490655645191617795705251400520850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (214927364762877988296745685253516886147220676266787632487830968548869390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3809349550377418478323082129757415055253593281 : Int) * (61719928308265382157409 : Int) * (214927364762877988296745685253516886147220676266787632487830968548869390625 : Int) = (235112781150417236226219244556197012077768953347888754072511206768929 : Int) * 35880719447841490655645191617795705251400520850625 * 5990051706608340343037025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogP2 * (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (235112781150417236226219244556197012077768953347888754072511206768929) (214927364762877988296745685253516886147220676266787632487830968548869390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214927364762877988296745685253516886147220676266787632487830968548869390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (214927364762877988296745685253516886147220676266787632487830968548869390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (235112781150417236226219244556197012077768953347888754072511206768929 : Int) * 214927364762877988296745685253516886147220676266787632487830968548869390625 = (235112781150417236226219244556197012077768953347888754072511206768929 : Int) * 214927364762877988296745685253516886147220676266787632487830968548869390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F04LogP2 * (q11EdgeS005G033082F04LogY ^ 2)) = q11EdgeS005G033082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 2 q11EdgeS005G033082F04LogP2 q11EdgeS005G033082F04LogP3 q11EdgeS005G033082F04LogP2_exact hBridge19
theorem q11EdgeS005G033082F04LogP4_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F04LogP4 := by
  have hBridge1 : q11EdgeS005G033082F04LogP4 = N3.frac (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961) (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625) := by simp only [q11EdgeS005G033082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F04LogP3 = N3.frac (235112781150417236226219244556197012077768953347888754072511206768929) (214927364762877988296745685253516886147220676266787632487830968548869390625) := by simp only [q11EdgeS005G033082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge10 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge9.trans hBridge8
  have hInt11 : (214927364762877988296745685253516886147220676266787632487830968548869390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235112781150417236226219244556197012077768953347888754072511206768929 : Int) * (61719928308265382157409 : Int) * (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 : Int) = (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961 : Int) * 214927364762877988296745685253516886147220676266787632487830968548869390625 * 5990051706608340343037025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogP3 * (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961) (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961 : Int) * 1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 = (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961 : Int) * 1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F04LogP3 * (q11EdgeS005G033082F04LogY ^ 2)) = q11EdgeS005G033082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 3 q11EdgeS005G033082F04LogP3 q11EdgeS005G033082F04LogP4 q11EdgeS005G033082F04LogP3_exact hBridge19
theorem q11EdgeS005G033082F04LogP5_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F04LogP5 := by
  have hBridge1 : q11EdgeS005G033082F04LogP5 = N3.frac (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049) (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625) := by simp only [q11EdgeS005G033082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F04LogP4 = N3.frac (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961) (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625) := by simp only [q11EdgeS005G033082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge10 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge9.trans hBridge8
  have hInt11 : (1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14511143996960640321265880038988612115255467663025528439041737306175954260816800462168344961 : Int) * (61719928308265382157409 : Int) * (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 : Int) = (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049 : Int) * 1287426028094710566074662520948905679833548492501948606529863310790370284510365015215535373562890625 * 5990051706608340343037025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogP4 * (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049) (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049 : Int) * 7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 = (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049 : Int) * 7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F04LogP4 * (q11EdgeS005G033082F04LogY ^ 2)) = q11EdgeS005G033082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 4 q11EdgeS005G033082F04LogP4 q11EdgeS005G033082F04LogP5 q11EdgeS005G033082F04LogP4_exact hBridge19
theorem q11EdgeS005G033082F04LogP6_exact : (q11EdgeS005G033082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F04LogP6 := by
  have hBridge1 : q11EdgeS005G033082F04LogP6 = N3.frac (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041) (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625) := by simp only [q11EdgeS005G033082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F04LogP5 = N3.frac (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049) (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625) := by simp only [q11EdgeS005G033082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge10 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge9.trans hBridge8
  have hInt11 : (7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (895626767163326289226690277880220998688635484184477088601068124914344123002008472768466385601095959659897113966049 : Int) * (61719928308265382157409 : Int) * (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 : Int) = (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041 : Int) * 7711748476720718147457688767926044226632253290127747764500135941146299464489114983132590122309155559342893462090150400390625 * 5990051706608340343037025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F04LogP5 * (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041) (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041 : Int) * 46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 = (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041 : Int) * 46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F04LogP5 * (q11EdgeS005G033082F04LogY ^ 2)) = q11EdgeS005G033082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04LogY ^ 2) 5 q11EdgeS005G033082F04LogP5 q11EdgeS005G033082F04LogP6 q11EdgeS005G033082F04LogP5_exact hBridge19
def q11EdgeS005G033082F04LogPositive : QI := ⟨((3272481958175 : Rat) / 1099511627776), ((3272481958177 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F04LogPositive_exact : logPos q11EdgeS005G033082F04LogArgument q11EdgeS005G033082F04LogK = q11EdgeS005G033082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082F04LogArgument q11EdgeS005G033082F04LogK q11EdgeS005G033082F04LogDown q11EdgeS005G033082F04LogUp q11EdgeS005G033082F04LogY q11EdgeS005G033082F04LogH0 q11EdgeS005G033082F04LogP6 q11EdgeS005G033082F04LogPositive
    q11EdgeS005G033082F04LogDown_exact q11EdgeS005G033082F04LogUp_exact q11EdgeS005G033082F04LogY_exact q11EdgeS005G033082F04LogH0_exact q11EdgeS005G033082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04LogDown = N3.frac (1347946585679) (1099511627776) := by simp only [q11EdgeS005G033082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F04LogUp = N3.frac (84246661605) (68719476736) := by simp only [q11EdgeS005G033082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F04LogY = N3.frac (248434957903) (2447458213455) := by simp only [q11EdgeS005G033082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082F04LogH0 = N3.frac (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788) (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375) := by simp only [q11EdgeS005G033082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F04LogP6 = N3.frac (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041) (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625) := by simp only [q11EdgeS005G033082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1347946585679 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2447458213455 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2447458213455 ≤ (248434957903 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (248434957903 : Int) * (54168800366446021672884847307502171584010567859836535596922956830181113775647519118043602476600170699552559596815447159768788 : Int) * (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) = (13457423638694028368024972677405884893554748254165614525482915756440331320718644798657550068992629950305954204370744267997279761993331564 : Int) * 2447458213455 * 53982239337045027032203821375482309586425773030894234351500951588024096251423804881928130856164088915400254234631052802734375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0) = N3.frac (13457423638694028368024972677405884893554748254165614525482915756440331320718644798657550068992629950305954204370744267997279761993331564) (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13457423638694028368024972677405884893554748254165614525482915756440331320718644798657550068992629950305954204370744267997279761993331564 : Int) * (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) = (26914847277388056736049945354811769787109496508331229050965831512880662641437289597315100137985259900611908408741488535994559523986663128 : Int) * 1 * 132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) = N3.frac (26914847277388056736049945354811769787109496508331229050965831512880662641437289597315100137985259900611908408741488535994559523986663128) (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (113057326995144892764036950533653191043457503710588270996505109080762357568775543305644791238637316774325647474577659920771919482272591295289557697747523193359375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (248434957903 : Int) * (55278019860283990461586048360587423630467242858132488399569756510658790613256647625970828672550918952792425275690026556018374827999807041 : Int) * (113057326995144892764036950533653191043457503710588270996505109080762357568775543305644791238637316774325647474577659920771919482272591295289557697747523193359375 : Int) = (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * 2447458213455 * 46193772123915206738467624847513758854046977525248924943551977298435782485814094785772498952614734489395731015858860879581496569585357965058837890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) = N3.frac (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023) (113057326995144892764036950533653191043457503710588270996505109080762357568775543305644791238637316774325647474577659920771919482272591295289557697747523193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2447458213455 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (248434957903 : Int) * (248434957903 : Int) * (5990051706608340343037025 : Int) = (61719928308265382157409 : Int) * 2447458213455 * 2447458213455 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) = N3.frac (61719928308265382157409) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082F04LogY ^ 2) = (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogY) := pow_two q11EdgeS005G033082F04LogY
  have hBridge38 : (q11EdgeS005G033082F04LogY ^ 2) = N3.frac (61719928308265382157409) (5990051706608340343037025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5990051706608340343037025 - (61719928308265382157409 : Int) * 1) * (5990051706608340343037025 : Int) = (5928331778300074960879616 : Int) * 1 * 5990051706608340343037025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2)) = N3.frac (5928331778300074960879616) (5990051706608340343037025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (113057326995144892764036950533653191043457503710588270996505109080762357568775543305644791238637316774325647474577659920771919482272591295289557697747523193359375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5990051706608340343037025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (111892413826003745526351670119074434420332768595457954206727872078410426129783009286086713220384994634688831120849087794700013080474216099500929528627200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5928331778300074960879616 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * 5990051706608340343037025 * (111892413826003745526351670119074434420332768595457954206727872078410426129783009286086713220384994634688831120849087794700013080474216099500929528627200000000000 : Int) = (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * 113057326995144892764036950533653191043457503710588270996505109080762357568775543305644791238637316774325647474577659920771919482272591295289557697747523193359375 * (5928331778300074960879616 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))) = N3.frac (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023) (111892413826003745526351670119074434420332768595457954206727872078410426129783009286086713220384994634688831120849087794700013080474216099500929528627200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (111892413826003745526351670119074434420332768595457954206727872078410426129783009286086713220384994634688831120849087794700013080474216099500929528627200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * (55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 : Int) = (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * 1 * 111892413826003745526351670119074434420332768595457954206727872078410426129783009286086713220384994634688831120849087794700013080474216099500929528627200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2)))) = N3.frac (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023) (55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G033082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G033082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G033082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G033082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((84246661605 : Int) * 1099511627776 - (1347946585679 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082F04LogUp - q11EdgeS005G033082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1347946585679 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1347946585679 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1347946585679 : Int) = (1 : Int) * 1099511627776 * (1347946585679 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082F04LogUp - q11EdgeS005G033082F04LogDown) / q11EdgeS005G033082F04LogDown) = N3.frac (1) (1347946585679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (130541149463671036447410281805586840157054896694700946574515850758145497151413510833767832090449160407136969640990602427150015260553252116084417783398400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((26914847277388056736049945354811769787109496508331229050965831512880662641437289597315100137985259900611908408741488535994559523986663128 : Int) * 55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 - (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * 132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625) * (130541149463671036447410281805586840157054896694700946574515850758145497151413510833767832090449160407136969640990602427150015260553252116084417783398400000000000 : Int) = (26593357403740101239052932943136950848857185675496409718224288657450254734698390669575589883401624554028290292017348487454227960328528030175824755988034357011421 : Int) * 132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 * 55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) = N3.frac (26593357403740101239052932943136950848857185675496409718224288657450254734698390669575589883401624554028290292017348487454227960328528030175824755988034357011421) (130541149463671036447410281805586840157054896694700946574515850758145497151413510833767832090449160407136969640990602427150015260553252116084417783398400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (130541149463671036447410281805586840157054896694700946574515850758145497151413510833767832090449160407136969640990602427150015260553252116084417783398400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1274815912731162465306741033257683985908739225534188931391756355060014620619272566736013985258292582100946969150298851827636867778840352696136892416000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((26593357403740101239052932943136950848857185675496409718224288657450254734698390669575589883401624554028290292017348487454227960328528030175824755988034357011421 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 130541149463671036447410281805586840157054896694700946574515850758145497151413510833767832090449160407136969640990602427150015260553252116084417783398400000000000) * (1274815912731162465306741033257683985908739225534188931391756355060014620619272566736013985258292582100946969150298851827636867778840352696136892416000000000000000000000 : Int) = (3794240978466133632775351971741339801022036867929797245944597113149298490766237505909103495382310820308967656565811006307342335443411345632174439384685925155553500929013 : Int) * 130541149463671036447410281805586840157054896694700946574515850758145497151413510833767832090449160407136969640990602427150015260553252116084417783398400000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogK : Rat) * L2.lo)) = N3.frac (3794240978466133632775351971741339801022036867929797245944597113149298490766237505909103495382310820308967656565811006307342335443411345632174439384685925155553500929013) (1274815912731162465306741033257683985908739225534188931391756355060014620619272566736013985258292582100946969150298851827636867778840352696136892416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((26914847277388056736049945354811769787109496508331229050965831512880662641437289597315100137985259900611908408741488535994559523986663128 : Int) * 55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 + (13732992536950851111948983463074658753986356907680622156743748302037476816801306806692967710771212921660951017663324916721377021688606927922957995023 : Int) * 132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625) * (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 : Int) = (15956014442282513122535222148995627663010920449809007630276078936509035336064739336832397589099715042007133571391059755321994085963936673766222952991004896592917 : Int) * 132119275046144445459129745415061874159350842381159723326984609471357899785000667996382330360934820631213274865342914883646043976416015625 * 55946206913001872763175835059537217210166384297728977103363936039205213064891504643043356610192497317344415560424543897350006540237108049750464764313600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) = N3.frac (15956014442282513122535222148995627663010920449809007630276078936509035336064739336832397589099715042007133571391059755321994085963936673766222952991004896592917) (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1347946585679 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((15956014442282513122535222148995627663010920449809007630276078936509035336064739336832397589099715042007133571391059755321994085963936673766222952991004896592917 : Int) * 1347946585679 + (1 : Int) * 78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000) * (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 : Int) = (15956014442340619794201850683691463102235598511410889676803273230600996394570960293329070695058894915820891823484365313578399244184795185547955774228764896592917 : Int) * 78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 * 1347946585679 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogUp - q11EdgeS005G033082F04LogDown) / q11EdgeS005G033082F04LogDown)) = N3.frac (15956014442340619794201850683691463102235598511410889676803273230600996394570960293329070695058894915820891823484365313578399244184795185547955774228764896592917) (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3824447738193487395920223099773051957726217676602566794175269065180043861857817700208041955774877746302840907450896555482910603336521058088410677248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((15956014442340619794201850683691463102235598511410889676803273230600996394570960293329070695058894915820891823484365313578399244184795185547955774228764896592917 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000) * (3824447738193487395920223099773051957726217676602566794175269065180043861857817700208041955774877746302840907450896555482910603336521058088410677248000000000000000000000 : Int) = (11382722935403115695742237051772950217538526218166659914701253829106007084873456850413016831761254365683004553940159298515923060779748480903731372707830826612396196277281 : Int) * 78324689678202621868446169083352104094232938016820567944709510454887298290848106500260699254269496244282181784594361456290009156331951269650650670039040000000000 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogUp - q11EdgeS005G033082F04LogDown) / q11EdgeS005G033082F04LogDown)) + ((q11EdgeS005G033082F04LogK : Rat) * L2.hi)) = N3.frac (11382722935403115695742237051772950217538526218166659914701253829106007084873456850413016831761254365683004553940159298515923060779748480903731372707830826612396196277281) (3824447738193487395920223099773051957726217676602566794175269065180043861857817700208041955774877746302840907450896555482910603336521058088410677248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1274815912731162465306741033257683985908739225534188931391756355060014620619272566736013985258292582100946969150298851827636867778840352696136892416000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3272481958175 : Int) * 1274815912731162465306741033257683985908739225534188931391756355060014620619272566736013985258292582100946969150298851827636867778840352696136892416000000000000000000000 ≤ (3794240978466133632775351971741339801022036867929797245944597113149298490766237505909103495382310820308967656565811006307342335443411345632174439384685925155553500929013 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3794240978466133632775351971741339801022036867929797245944597113149298490766237505909103495382310820308967656565811006307342335443411345632174439384685925155553500929013 : Int) * 1099511627776 < ((3272481958175 : Int)+1) * 1274815912731162465306741033257683985908739225534188931391756355060014620619272566736013985258292582100946969150298851827636867778840352696136892416000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogK : Rat) * L2.lo))) = N3.frac (3272481958175) 1099511627776 := root129_rdn_cert (3272481958175 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3824447738193487395920223099773051957726217676602566794175269065180043861857817700208041955774877746302840907450896555482910603336521058088410677248000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3272481958177 : Int)-1) * 3824447738193487395920223099773051957726217676602566794175269065180043861857817700208041955774877746302840907450896555482910603336521058088410677248000000000000000000000 < (11382722935403115695742237051772950217538526218166659914701253829106007084873456850413016831761254365683004553940159298515923060779748480903731372707830826612396196277281 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (11382722935403115695742237051772950217538526218166659914701253829106007084873456850413016831761254365683004553940159298515923060779748480903731372707830826612396196277281 : Int) * 1099511627776 ≤ (3272481958177 : Int) * 3824447738193487395920223099773051957726217676602566794175269065180043861857817700208041955774877746302840907450896555482910603336521058088410677248000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogUp - q11EdgeS005G033082F04LogDown) / q11EdgeS005G033082F04LogDown)) + ((q11EdgeS005G033082F04LogK : Rat) * L2.hi))) = N3.frac (3272481958177) 1099511627776 := root129_rup_cert (3272481958177 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082F04LogPositive.lo = N3.frac (3272481958175) (1099511627776) := by simp only [q11EdgeS005G033082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082F04LogPositive.hi = N3.frac (3272481958177) (1099511627776) := by simp only [q11EdgeS005G033082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3272481958175 : Int) * 1099511627776 = (3272481958175 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogK : Rat) * L2.lo))) = q11EdgeS005G033082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3272481958177 : Int) * 1099511627776 = (3272481958177 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F04LogY * q11EdgeS005G033082F04LogP6) / ((1 : Rat) - (q11EdgeS005G033082F04LogY ^ 2))))) + ((q11EdgeS005G033082F04LogUp - q11EdgeS005G033082F04LogDown) / q11EdgeS005G033082F04LogDown)) + ((q11EdgeS005G033082F04LogK : Rat) * L2.hi))) = q11EdgeS005G033082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082F04LogValue : QI := ⟨((3272481958175 : Rat) / 1099511627776), ((3272481958177 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F04LogValue_exact : logI q11EdgeS005G033082F04LogArgument = q11EdgeS005G033082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082F04LogArgument q11EdgeS005G033082F04LogK q11EdgeS005G033082F04LogPositive q11EdgeS005G033082F04LogValue q11EdgeS005G033082F04LogK_exact q11EdgeS005G033082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04LogArgument = N3.frac (770007434169054926599774923210808573472257669481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (770007434169054926599774923210808573472257669481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F04LogPositive.lo = N3.frac (3272481958175) (1099511627776) := by simp only [q11EdgeS005G033082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082F04LogPositive.hi = N3.frac (3272481958177) (1099511627776) := by simp only [q11EdgeS005G033082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082F04LogValue.lo = N3.frac (3272481958175) (1099511627776) := by simp only [q11EdgeS005G033082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082F04LogValue.hi = N3.frac (3272481958177) (1099511627776) := by simp only [q11EdgeS005G033082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3272481958175 : Int) * 1099511627776 = (3272481958175 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F04LogPositive.lo = q11EdgeS005G033082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3272481958177 : Int) * 1099511627776 = (3272481958177 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082F04LogPositive.hi = q11EdgeS005G033082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082F04AtanMagnitude : Rat := ((874610461539536499043309 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082F04AtanReduced : Rat := ((71161609977950000000000 : Rat) / 874610461539536499043309)
def q11EdgeS005G033082F04AtanRatio : Rat := ((71161609977950000000000 : Rat) / 874610461539536499043309)
def q11EdgeS005G033082F04AtanDown : Rat := ((44730209083 : Rat) / 549755813888)
def q11EdgeS005G033082F04AtanUp : Rat := ((89460418167 : Rat) / 1099511627776)
def q11EdgeS005G033082F04AtanIndex : Nat := 0
theorem q11EdgeS005G033082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082F04AtanArgument = q11EdgeS005G033082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082F04AtanArgument = N3.frac (874610461539536499043309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 71161609977950000000000 ≤ (874610461539536499043309 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G033082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082F04AtanMagnitude = N3.frac (874610461539536499043309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (874610461539536499043309 : Int) * 71161609977950000000000 = (874610461539536499043309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082F04AtanArgument = q11EdgeS005G033082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082F04AtanMagnitude = q11EdgeS005G033082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G033082F04AtanMagnitude = N3.frac (874610461539536499043309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (874610461539536499043309 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (874610461539536499043309 : Int) = (71161609977950000000000 : Int) * 1 * (874610461539536499043309 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082F04AtanMagnitude) = N3.frac (71161609977950000000000) (874610461539536499043309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082F04AtanReduced = N3.frac (71161609977950000000000) (874610461539536499043309) := by simp only [q11EdgeS005G033082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 874610461539536499043309 = (71161609977950000000000 : Int) * 874610461539536499043309 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082F04AtanMagnitude) = q11EdgeS005G033082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082F04AtanIndex_exact : atIdx q11EdgeS005G033082F04AtanReduced = q11EdgeS005G033082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G033082F04AtanReduced = N3.frac (71161609977950000000000) (874610461539536499043309) := by simp only [q11EdgeS005G033082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (874610461539536499043309 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (71161609977950000000000 : Int) * 8 < (1 : Int) * 874610461539536499043309 := by decide +kernel
  have hBridge13 : q11EdgeS005G033082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G033082F04AtanIndex]
theorem q11EdgeS005G033082F04AtanRatio_exact : (q11EdgeS005G033082F04AtanReduced - (q11EdgeS005G033082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082F04AtanReduced * ((q11EdgeS005G033082F04AtanIndex : Rat) / 4)) = q11EdgeS005G033082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G033082F04AtanReduced = N3.frac (71161609977950000000000) (874610461539536499043309) := by simp only [q11EdgeS005G033082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G033082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G033082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G033082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 1 - (0 : Int) * 874610461539536499043309) * (874610461539536499043309 : Int) = (71161609977950000000000 : Int) * 874610461539536499043309 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082F04AtanReduced - ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (71161609977950000000000) (874610461539536499043309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 874610461539536499043309 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F04AtanReduced * ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082F04AtanReduced * ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (71161609977950000000000 : Int) * 1 * (874610461539536499043309 : Int) = (71161609977950000000000 : Int) * 874610461539536499043309 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082F04AtanReduced - ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F04AtanReduced * ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (71161609977950000000000) (874610461539536499043309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082F04AtanRatio = N3.frac (71161609977950000000000) (874610461539536499043309) := by simp only [q11EdgeS005G033082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (874610461539536499043309 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (71161609977950000000000 : Int) * 874610461539536499043309 = (71161609977950000000000 : Int) * 874610461539536499043309 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082F04AtanReduced - ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F04AtanReduced * ((q11EdgeS005G033082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082F04AtanDown_exact : rdn q11EdgeS005G033082F04AtanRatio = q11EdgeS005G033082F04AtanDown := by
  have hBridge1 : q11EdgeS005G033082F04AtanRatio = N3.frac (71161609977950000000000) (874610461539536499043309) := by simp only [q11EdgeS005G033082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (874610461539536499043309 : Nat) := by decide +kernel
  have hInt3 : (89460418166 : Int) * 874610461539536499043309 ≤ (71161609977950000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (71161609977950000000000 : Int) * 1099511627776 < ((89460418166 : Int)+1) * 874610461539536499043309 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082F04AtanRatio) = N3.frac (89460418166) 1099511627776 := root129_rdn_cert (89460418166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (89460418166 : Int) * 549755813888 = (44730209083 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082F04AtanRatio) = q11EdgeS005G033082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082F04AtanUp_exact : rup q11EdgeS005G033082F04AtanRatio = q11EdgeS005G033082F04AtanUp := by
  have hBridge1 : q11EdgeS005G033082F04AtanRatio = N3.frac (71161609977950000000000) (874610461539536499043309) := by simp only [q11EdgeS005G033082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (874610461539536499043309 : Nat) := by decide +kernel
  have hInt3 : ((89460418167 : Int)-1) * 874610461539536499043309 < (71161609977950000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (71161609977950000000000 : Int) * 1099511627776 ≤ (89460418167 : Int) * 874610461539536499043309 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082F04AtanRatio) = N3.frac (89460418167) 1099511627776 := root129_rup_cert (89460418167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F04AtanUp = N3.frac (89460418167) (1099511627776) := by simp only [q11EdgeS005G033082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (89460418167 : Int) * 1099511627776 = (89460418167 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082F04AtanRatio) = q11EdgeS005G033082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082F04AtanH0 : Rat := ((1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G033082F04AtanH1 : Rat := ((1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G033082F04AtanH2 : Rat := ((2720233992698437615769991012309671272598034075660462655041329910687277291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G033082F04AtanH3 : Rat := ((8996731514372063775757178089089009653010550133455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G033082F04AtanH4 : Rat := ((3306538879498750169133983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G033082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F04AtanP1 : Rat := ((2000791604608895700889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G033082F04AtanP2 : Rat := ((4003167045073439628471567046473106555390321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G033082F04AtanP3 : Rat := ((8009503015629938775732529776362691984392713051198454006261695369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G033082F04AtanP4 : Rat := ((16025346390762014225994235218928289083786463072526712175842303914676826872460660483041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G033082F04AtanP5 : Rat := ((32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G033082F04AtanP6 : Rat := ((64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G033082F04AtanH6_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 6 0 = q11EdgeS005G033082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082F04AtanH5_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 5 1 = q11EdgeS005G033082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2000791604608895700889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH6)) = q11EdgeS005G033082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F04AtanDown ^ 2) 5 0 q11EdgeS005G033082F04AtanH6 q11EdgeS005G033082F04AtanH5 q11EdgeS005G033082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4ae856e97727708 : q11EdgeS005G033082F04AtanH4 = N3.frac (3306538879498750169133983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanH4_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 4 2 = q11EdgeS005G033082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH4 = N3.frac (3306538879498750169133983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4ae856e97727708
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2000791604608895700889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2000791604608895700889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH5) = N3.frac (-2000791604608895700889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2000791604608895700889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306538879498750169133983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH5)) = N3.frac (3306538879498750169133983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306538879498750169133983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306538879498750169133983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH5)) = q11EdgeS005G033082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F04AtanDown ^ 2) 4 1 q11EdgeS005G033082F04AtanH5 q11EdgeS005G033082F04AtanH4 q11EdgeS005G033082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13c85ffe36379391 : q11EdgeS005G033082F04AtanH3 = N3.frac (8996731514372063775757178089089009653010550133455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanH3_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 3 3 = q11EdgeS005G033082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH3 = N3.frac (8996731514372063775757178089089009653010550133455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_13c85ffe36379391
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F04AtanH4 = N3.frac (3306538879498750169133983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4ae856e97727708
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2000791604608895700889 : Int) * (3306538879498750169133983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6615695230414004375445973334713075872933210887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH4) = N3.frac (-6615695230414004375445973334713075872933210887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6615695230414004375445973334713075872933210887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996731514372063775757178089089009653010550133455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH4)) = N3.frac (8996731514372063775757178089089009653010550133455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996731514372063775757178089089009653010550133455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996731514372063775757178089089009653010550133455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH4)) = q11EdgeS005G033082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F04AtanDown ^ 2) 3 2 q11EdgeS005G033082F04AtanH4 q11EdgeS005G033082F04AtanH3 q11EdgeS005G033082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee38dcd196ee8b7a : q11EdgeS005G033082F04AtanH2 = N3.frac (2720233992698437615769991012309671272598034075660462655041329910687277291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanH2_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 2 4 = q11EdgeS005G033082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH2 = N3.frac (2720233992698437615769991012309671272598034075660462655041329910687277291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee38dcd196ee8b7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F04AtanH3 = N3.frac (8996731514372063775757178089089009653010550133455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_13c85ffe36379391
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2000791604608895700889 : Int) * (8996731514372063775757178089089009653010550133455 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2571512126125128810834461830406161314521015463802084160605936387448785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH3) = N3.frac (-2571512126125128810834461830406161314521015463802084160605936387448785) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2571512126125128810834461830406161314521015463802084160605936387448785 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720233992698437615769991012309671272598034075660462655041329910687277291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH3)) = N3.frac (2720233992698437615769991012309671272598034075660462655041329910687277291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720233992698437615769991012309671272598034075660462655041329910687277291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720233992698437615769991012309671272598034075660462655041329910687277291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH3)) = q11EdgeS005G033082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F04AtanDown ^ 2) 2 3 q11EdgeS005G033082F04AtanH3 q11EdgeS005G033082F04AtanH2 q11EdgeS005G033082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15656e6fc0641538 : q11EdgeS005G033082F04AtanH1 = N3.frac (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanH1_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 1 5 = q11EdgeS005G033082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH1 = N3.frac (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15656e6fc0641538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F04AtanH2 = N3.frac (2720233992698437615769991012309671272598034075660462655041329910687277291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee38dcd196ee8b7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2000791604608895700889 : Int) * (2720233992698437615769991012309671272598034075660462655041329910687277291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5442621335162770069116574093054161687067669761729122973425023822224574678683274241798538211699 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH2) = N3.frac (-5442621335162770069116574093054161687067669761729122973425023822224574678683274241798538211699) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5442621335162770069116574093054161687067669761729122973425023822224574678683274241798538211699 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH2)) = N3.frac (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH2)) = q11EdgeS005G033082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F04AtanDown ^ 2) 1 4 q11EdgeS005G033082F04AtanH2 q11EdgeS005G033082F04AtanH1 q11EdgeS005G033082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f6c852ce7183b8f : q11EdgeS005G033082F04AtanH0 = N3.frac (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanH0_exact : hsum (-q11EdgeS005G033082F04AtanDown ^ 2) 0 6 = q11EdgeS005G033082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge8 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (-2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F04AtanH0 = N3.frac (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4f6c852ce7183b8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F04AtanH1 = N3.frac (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15656e6fc0641538
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2000791604608895700889 : Int) * (1371267772910736306474549759961539974677956729413457232656504137469440482953370205265188744384141 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2743621047710538895145230870375144628978517020651070850526829257787126751039791599884909241078728362176819396851201349 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH1) = N3.frac (-2743621047710538895145230870375144628978517020651070850526829257787126751039791599884909241078728362176819396851201349) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2743621047710538895145230870375144628978517020651070850526829257787126751039791599884909241078728362176819396851201349 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH1)) = N3.frac (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F04AtanDown ^ 2)) * q11EdgeS005G033082F04AtanH1)) = q11EdgeS005G033082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F04AtanDown ^ 2) 0 5 q11EdgeS005G033082F04AtanH1 q11EdgeS005G033082F04AtanH0 q11EdgeS005G033082F04AtanH1_exact hBridge33
theorem q11EdgeS005G033082F04AtanP0_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_36435b44862eb997 : q11EdgeS005G033082F04AtanP1 = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanP1_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP1 = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36435b44862eb997
  have hBridge2 : q11EdgeS005G033082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge10 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2000791604608895700889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F04AtanP0 * (q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2000791604608895700889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2000791604608895700889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F04AtanP0 * (q11EdgeS005G033082F04AtanDown ^ 2)) = q11EdgeS005G033082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04AtanDown ^ 2) 0 q11EdgeS005G033082F04AtanP0 q11EdgeS005G033082F04AtanP1 q11EdgeS005G033082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e38777a9de19d601 : q11EdgeS005G033082F04AtanP2 = N3.frac (4003167045073439628471567046473106555390321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanP2_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP2 = N3.frac (4003167045073439628471567046473106555390321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e38777a9de19d601
  have hBridge2 : q11EdgeS005G033082F04AtanP1 = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36435b44862eb997
  have hBridge3 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge10 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2000791604608895700889 : Int) * (2000791604608895700889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4003167045073439628471567046473106555390321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F04AtanP1 * (q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (4003167045073439628471567046473106555390321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4003167045073439628471567046473106555390321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4003167045073439628471567046473106555390321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F04AtanP1 * (q11EdgeS005G033082F04AtanDown ^ 2)) = q11EdgeS005G033082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04AtanDown ^ 2) 1 q11EdgeS005G033082F04AtanP1 q11EdgeS005G033082F04AtanP2 q11EdgeS005G033082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c63e9efc6226d9a2 : q11EdgeS005G033082F04AtanP3 = N3.frac (8009503015629938775732529776362691984392713051198454006261695369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanP3_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP3 = N3.frac (8009503015629938775732529776362691984392713051198454006261695369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c63e9efc6226d9a2
  have hBridge2 : q11EdgeS005G033082F04AtanP2 = N3.frac (4003167045073439628471567046473106555390321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e38777a9de19d601
  have hBridge3 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge10 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4003167045073439628471567046473106555390321 : Int) * (2000791604608895700889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8009503015629938775732529776362691984392713051198454006261695369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F04AtanP2 * (q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (8009503015629938775732529776362691984392713051198454006261695369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8009503015629938775732529776362691984392713051198454006261695369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8009503015629938775732529776362691984392713051198454006261695369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F04AtanP2 * (q11EdgeS005G033082F04AtanDown ^ 2)) = q11EdgeS005G033082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04AtanDown ^ 2) 2 q11EdgeS005G033082F04AtanP2 q11EdgeS005G033082F04AtanP3 q11EdgeS005G033082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50926ad28a166de9 : q11EdgeS005G033082F04AtanP4 = N3.frac (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanP4_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP4 = N3.frac (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_50926ad28a166de9
  have hBridge2 : q11EdgeS005G033082F04AtanP3 = N3.frac (8009503015629938775732529776362691984392713051198454006261695369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c63e9efc6226d9a2
  have hBridge3 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge10 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8009503015629938775732529776362691984392713051198454006261695369 : Int) * (2000791604608895700889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F04AtanP3 * (q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F04AtanP3 * (q11EdgeS005G033082F04AtanDown ^ 2)) = q11EdgeS005G033082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04AtanDown ^ 2) 3 q11EdgeS005G033082F04AtanP3 q11EdgeS005G033082F04AtanP4 q11EdgeS005G033082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed144bdd73d6cb5b : q11EdgeS005G033082F04AtanP5 = N3.frac (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanP5_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP5 = N3.frac (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed144bdd73d6cb5b
  have hBridge2 : q11EdgeS005G033082F04AtanP4 = N3.frac (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_50926ad28a166de9
  have hBridge3 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge10 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16025346390762014225994235218928289083786463072526712175842303914676826872460660483041 : Int) * (2000791604608895700889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F04AtanP4 * (q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F04AtanP4 * (q11EdgeS005G033082F04AtanDown ^ 2)) = q11EdgeS005G033082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04AtanDown ^ 2) 4 q11EdgeS005G033082F04AtanP4 q11EdgeS005G033082F04AtanP5 q11EdgeS005G033082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_973624c1025724f1 : q11EdgeS005G033082F04AtanP6 = N3.frac (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanP6_exact : (q11EdgeS005G033082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G033082F04AtanP6 = N3.frac (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_973624c1025724f1
  have hBridge2 : q11EdgeS005G033082F04AtanP5 = N3.frac (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed144bdd73d6cb5b
  have hBridge3 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44730209083 : Int) * (44730209083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2000791604608895700889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F04AtanDown ^ 2) = (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanDown) := pow_two q11EdgeS005G033082F04AtanDown
  have hBridge10 : (q11EdgeS005G033082F04AtanDown ^ 2) = N3.frac (2000791604608895700889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32063378519586105748089867505366971373427676785469254865706322150985997435844563267196460864665114993123449 : Int) * (2000791604608895700889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F04AtanP5 * (q11EdgeS005G033082F04AtanDown ^ 2)) = N3.frac (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F04AtanP5 * (q11EdgeS005G033082F04AtanDown ^ 2)) = q11EdgeS005G033082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F04AtanDown ^ 2) 5 q11EdgeS005G033082F04AtanP5 q11EdgeS005G033082F04AtanP6 q11EdgeS005G033082F04AtanP5_exact hBridge19
def q11EdgeS005G033082F04AtanSeries : QI := ⟨((218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Rat) / (6435 * 2 ^ 507)), ((218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G033082F04AtanShifted : QI := ⟨((218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Rat) / (6435 * 2 ^ 507)), ((218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G033082F04AtanPositive : QI := ⟨((76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103 : Rat) / (122737884521484375 * 2 ^ 507)), ((76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS005G033082F04AtanValue : QI := ⟨((1637845038809 : Rat) / 1099511627776), ((1637845038811 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aa6861ad9f2aafed : q11EdgeS005G033082F04AtanSeries.lo = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b7b1a8e0ee7e118 : q11EdgeS005G033082F04AtanSeries.hi = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanSeries_exact : atser q11EdgeS005G033082F04AtanRatio = q11EdgeS005G033082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082F04AtanRatio q11EdgeS005G033082F04AtanDown q11EdgeS005G033082F04AtanUp q11EdgeS005G033082F04AtanH0 q11EdgeS005G033082F04AtanP6 q11EdgeS005G033082F04AtanSeries
    q11EdgeS005G033082F04AtanDown_exact q11EdgeS005G033082F04AtanUp_exact q11EdgeS005G033082F04AtanH0_exact q11EdgeS005G033082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04AtanDown = N3.frac (44730209083) (549755813888) := by simp only [q11EdgeS005G033082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F04AtanUp = N3.frac (89460418167) (1099511627776) := by simp only [q11EdgeS005G033082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F04AtanH0 = N3.frac (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4f6c852ce7183b8f
  have hBridge7 : q11EdgeS005G033082F04AtanP6 = N3.frac (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_973624c1025724f1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (44730209083 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (44730209083 : Int) * (1245511935254066562549854759502174540715947623067694279590075105788717338969991840569719045713675399138577155336068729531 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (55712009279286356068854101003814948199383833692294838988787119013602670194515118891487534753339935555862034249309723403179806530073 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanH0) = N3.frac (55712009279286356068854101003814948199383833692294838988787119013602670194515118891487534753339935555862034249309723403179806530073) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44730209083 : Int) * (64152138557385083272387035015879912810502012417167038542080613321626828587366375825176819678776235170186438662727880894156046161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) = N3.frac (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) / (13 : Rat)) = N3.frac (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((55712009279286356068854101003814948199383833692294838988787119013602670194515118891487534753339935555862034249309723403179806530073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanH0) - ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) / (13 : Rat))) = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((55712009279286356068854101003814948199383833692294838988787119013602670194515118891487534753339935555862034249309723403179806530073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2869538570793420768519237916758750725233565173612143852523185327717243168415099522984115799676649896734017489474973031529120937610129480363 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218892981061103443521093426863660735527753508813623138390650918818561232571060346762930830500897557087407801400854217599733751362340872551744917933211979941 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanH0) + ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) / (13 : Rat))) = N3.frac (218892981061103443521093426863660735527753508813623138390650918818561232571060346762930830500897557087407801400854217599733751362340872551744917933211979941) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((89460418167 : Int) * 549755813888 - (44730209083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082F04AtanUp - q11EdgeS005G033082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((218892981061103443521093426863660735527753508813623138390650918818561232571060346762930830500897557087407801400854217599733751362340872551744917933211979941 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanH0) + ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F04AtanUp - q11EdgeS005G033082F04AtanDown)) = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082F04AtanSeries.lo = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa6861ad9f2aafed
  have hBridge52 : q11EdgeS005G033082F04AtanSeries.hi = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b7b1a8e0ee7e118
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanH0) - ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) / (13 : Rat))) = q11EdgeS005G033082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanH0) + ((q11EdgeS005G033082F04AtanDown * q11EdgeS005G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F04AtanUp - q11EdgeS005G033082F04AtanDown)) = q11EdgeS005G033082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af4efeb4eebc4e42 : q11EdgeS005G033082F04AtanShifted.lo = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf7bd33c00190338 : q11EdgeS005G033082F04AtanShifted.hi = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanShifted_exact : atanS q11EdgeS005G033082F04AtanReduced = q11EdgeS005G033082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082F04AtanReduced q11EdgeS005G033082F04AtanRatio q11EdgeS005G033082F04AtanIndex q11EdgeS005G033082F04AtanSeries q11EdgeS005G033082F04AtanShifted
    q11EdgeS005G033082F04AtanIndex_exact q11EdgeS005G033082F04AtanRatio_exact q11EdgeS005G033082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04AtanSeries.lo = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa6861ad9f2aafed
  have hBridge5 : q11EdgeS005G033082F04AtanSeries.hi = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b7b1a8e0ee7e118
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G033082F04AtanSeries.lo) = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G033082F04AtanSeries.hi) = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G033082F04AtanShifted.lo = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af4efeb4eebc4e42
  have hBridge17 : q11EdgeS005G033082F04AtanShifted.hi = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7bd33c00190338
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G033082F04AtanSeries.lo) = q11EdgeS005G033082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G033082F04AtanSeries.hi) = q11EdgeS005G033082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G033082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_82a38a45a04b3b5b : q11EdgeS005G033082F04AtanPositive.lo = N3.frac (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5135f971d8a5a269 : q11EdgeS005G033082F04AtanPositive.hi = N3.frac (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F04AtanPositive_exact : atanP q11EdgeS005G033082F04AtanMagnitude = q11EdgeS005G033082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082F04AtanMagnitude q11EdgeS005G033082F04AtanReduced q11EdgeS005G033082F04AtanShifted q11EdgeS005G033082F04AtanPositive
    q11EdgeS005G033082F04AtanReduced_exact q11EdgeS005G033082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04AtanMagnitude = N3.frac (874610461539536499043309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (874610461539536499043309 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082F04AtanShifted.lo = N3.frac (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af4efeb4eebc4e42
  have hBridge24 : q11EdgeS005G033082F04AtanShifted.hi = N3.frac (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7bd33c00190338
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (218892981063555647124765718124517739699350069504234982756867848671561559113441849099271796292581415702302036121851957626804826999344315877367015115334291621 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F04AtanShifted.hi) = N3.frac (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (218892981061100602677908341377099901482215917650405157161129042796147234617585906692194099552369802812766121517456450922419171139039658722016683905026420571 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F04AtanShifted.lo) = N3.frac (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082F04AtanPositive.lo = N3.frac (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82a38a45a04b3b5b
  have hBridge46 : q11EdgeS005G033082F04AtanPositive.hi = N3.frac (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5135f971d8a5a269
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F04AtanShifted.hi) = q11EdgeS005G033082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F04AtanShifted.lo) = q11EdgeS005G033082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082F04AtanValue_exact : atanI q11EdgeS005G033082F04AtanArgument = q11EdgeS005G033082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082F04AtanArgument q11EdgeS005G033082F04AtanMagnitude q11EdgeS005G033082F04AtanPositive q11EdgeS005G033082F04AtanValue
    q11EdgeS005G033082F04AtanMagnitude_exact q11EdgeS005G033082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04AtanArgument = N3.frac (874610461539536499043309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71161609977950000000000 ≤ (874610461539536499043309 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G033082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F04AtanPositive.lo = N3.frac (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82a38a45a04b3b5b
  have hBridge10 : q11EdgeS005G033082F04AtanPositive.hi = N3.frac (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5135f971d8a5a269
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1637845038809 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45094145990512679433285232849548086081405147743280546940153876411796586489041293194800467801285318553020538724605218976338917778226775250411119868373735106028751896444928 rfl
  have hInt13 : (76605405930068279104211098308007610449039523302631980663839848211669973764589378279669933425379578454117998625685251120042690840565945409991465220656496012978310441309103 : Int) * 1099511627776 < ((1637845038809 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6332290927972850189602647275172618372974958619725121810639531678287937387579997724813406818141422783077986207916385166591533993923548246410581974979864893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS005G033082F04AtanPositive.lo) = N3.frac (1637845038809) 1099511627776 := root129_rdn_cert (1637845038809 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1637845038811 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45153723072905390251224525754035192422022403717847583782831372753546459024395471481518303977634297302295814945426455709251537290049861690965472166293183887170034410192895 rfl
  have hInt17 : (76605405930115105361160303871113714515785214073758624988032426040608230648684835920841289896771725987083986291865490041879465048257435593855957476051745293006669438807121 : Int) * 1099511627776 ≤ (1637845038811 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6272713845580139371663354370685512032357702645158084967962035336538064852225819438095570641792444033802709987095148433678914482100461805856229677060416112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS005G033082F04AtanPositive.hi) = N3.frac (1637845038811) 1099511627776 := root129_rup_cert (1637845038811 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G033082F04AtanValue.lo = N3.frac (1637845038809) (1099511627776) := by simp only [q11EdgeS005G033082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G033082F04AtanValue.hi = N3.frac (1637845038811) (1099511627776) := by simp only [q11EdgeS005G033082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1637845038809 : Int) * 1099511627776 = (1637845038809 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G033082F04AtanPositive.lo) = q11EdgeS005G033082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1637845038811 : Int) * 1099511627776 = (1637845038811 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G033082F04AtanPositive.hi) = q11EdgeS005G033082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G033082F04 : EV := ⟨⟨((739387922217 : Rat) / 274877906944), ((1478775844437 : Rat) / 549755813888)⟩, ⟨((3272481958175 : Rat) / 2199023255552), ((3272481958177 : Rat) / 2199023255552)⟩, ⟨((1637845038809 : Rat) / 1099511627776), ((1637845038811 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082F04AtU_exact : edge q11EdgeS005G033082F04U q11EdgeS005G033082Y = q11EdgeS005G033082F04 := by
  refine q11Edge082_exact q11EdgeS005G033082F04U q11EdgeS005G033082Y q11EdgeS005G033082F04LogArgument q11EdgeS005G033082F04AtanArgument q11EdgeS005G033082F04LogValue q11EdgeS005G033082F04AtanValue q11EdgeS005G033082F04
    q11EdgeS005G033082F04LogArgument_exact q11EdgeS005G033082F04AtanArgument_exact q11EdgeS005G033082F04LogValue_exact q11EdgeS005G033082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F04U = N3.frac (874610461539536499043309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (198130364968397742205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 198130364968397742205000 ≤ (874610461539536499043309 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G033082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082F04LogValue.lo = N3.frac (3272481958175) (1099511627776) := by simp only [q11EdgeS005G033082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082F04LogValue.hi = N3.frac (3272481958177) (1099511627776) := by simp only [q11EdgeS005G033082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3272481958175 : Int) * (2199023255552 : Int) = (3272481958175 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) = N3.frac (3272481958175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3272481958177 : Int) * (2199023255552 : Int) = (3272481958177 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) = N3.frac (3272481958177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082F04AtanValue.lo = N3.frac (1637845038809) (1099511627776) := by simp only [q11EdgeS005G033082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082F04AtanValue.hi = N3.frac (1637845038811) (1099511627776) := by simp only [q11EdgeS005G033082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3272481958175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1073458702623 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) - (1 : Rat)) = N3.frac (1073458702623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (874610461539536499043309 : Int) * (1073458702623 : Int) * (435693280196511936660845530972160000 : Int) = (938858211344734089483785959828899507 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) - (1 : Rat))) = N3.frac (938858211344734089483785959828899507) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (1637845038809 : Int) * (340385375153524950516285571072 : Int) = (182112015400072561537908671875 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.lo) = N3.frac (182112015400072561537908671875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (33514867707423995127757348536320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((938858211344734089483785959828899507 : Int) * 340385375153524950516285571072 + (182112015400072561537908671875 : Int) * 435693280196511936660845530972160000) * (33514867707423995127757348536320000 : Int) = (90150891619755920634793004602223039 : Int) * 435693280196511936660845530972160000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.lo)) = N3.frac (90150891619755920634793004602223039) (33514867707423995127757348536320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3272481958177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1073458702625 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) - (1 : Rat)) = N3.frac (1073458702625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3485546241572095493286764247777280 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (874610461539536499043309 : Int) * (1073458702625 : Int) * (3485546241572095493286764247777280 : Int) = (7510865690771866483254920262615889 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) - (1 : Rat))) = N3.frac (7510865690771866483254920262615889) (3485546241572095493286764247777280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (1637845038811 : Int) * (340385375153524950516285571072 : Int) = (182112015400294941569089765625 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.hi) = N3.frac (182112015400294941569089765625) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3485546241572095493286764247777280 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3485546241572095493286764247777280 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7510865690771866483254920262615889 : Int) * 340385375153524950516285571072 + (182112015400294941569089765625 : Int) * 3485546241572095493286764247777280) * (3485546241572095493286764247777280 : Int) = (9375692728470886684922399462615889 : Int) * 3485546241572095493286764247777280 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.hi)) = N3.frac (9375692728470886684922399462615889) (3485546241572095493286764247777280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (33514867707423995127757348536320000 : Nat) := by decide +kernel
  have hInt79 : (2957551688868 : Int) * 33514867707423995127757348536320000 ≤ (90150891619755920634793004602223039 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (90150891619755920634793004602223039 : Int) * 1099511627776 < ((2957551688868 : Int)+1) * 33514867707423995127757348536320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.lo))) = N3.frac (2957551688868) 1099511627776 := root129_rdn_cert (2957551688868 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3485546241572095493286764247777280 : Nat) := by decide +kernel
  have hInt83 : ((2957551688874 : Int)-1) * 3485546241572095493286764247777280 < (9375692728470886684922399462615889 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9375692728470886684922399462615889 : Int) * 1099511627776 ≤ (2957551688874 : Int) * 3485546241572095493286764247777280 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.hi))) = N3.frac (2957551688874) 1099511627776 := root129_rup_cert (2957551688874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082F04.g.lo = N3.frac (739387922217) (274877906944) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2957551688868 : Int) * 274877906944 = (739387922217 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.lo))) = q11EdgeS005G033082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082F04.g.hi = N3.frac (1478775844437) (549755813888) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2957551688874 : Int) * 549755813888 = (1478775844437 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F04AtanValue.hi))) = q11EdgeS005G033082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082F04.l.lo = N3.frac (3272481958175) (2199023255552) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3272481958175 : Int) * 2199023255552 = (3272481958175 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.lo) = q11EdgeS005G033082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082F04.l.hi = N3.frac (3272481958177) (2199023255552) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3272481958177 : Int) * 2199023255552 = (3272481958177 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F04LogValue.hi) = q11EdgeS005G033082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082F04.a.lo = N3.frac (1637845038809) (1099511627776) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1637845038809 : Int) * 1099511627776 = (1637845038809 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082F04AtanValue.lo = q11EdgeS005G033082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082F04.a.hi = N3.frac (1637845038811) (1099511627776) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1637845038811 : Int) * 1099511627776 = (1637845038811 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082F04AtanValue.hi = q11EdgeS005G033082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082F04_exact : edge (q11EdgeS005G033082X + frequencyEdge 4) q11EdgeS005G033082Y = q11EdgeS005G033082F04 := by
  rw [q11EdgeS005G033082F04U_exact]
  exact q11EdgeS005G033082F04AtU_exact

end Li2Lean.P0.Q11Data
end
