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

def q11EdgeS005G033082P04U : Rat := ((-165573954544551647532941 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082P04LogArgument : Rat := ((32478709158175128174509472568268407891680109481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082P04AtanArgument : Rat := ((-165573954544551647532941 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082P04U_exact : q11EdgeS005G033082X - pinnedEdge 4 = q11EdgeS005G033082P04U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (24 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (-165573954544551647532941 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 4) = N3.frac (-165573954544551647532941) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P04U = N3.frac (-165573954544551647532941) (198130364968397742205000) := by simp only [q11EdgeS005G033082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-165573954544551647532941 : Int) * 198130364968397742205000 = (-165573954544551647532941 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 4) = q11EdgeS005G033082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P04LogArgument_exact : q11EdgeS005G033082P04U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P04LogArgument := by
  have hBridge1 : q11EdgeS005G033082P04U = N3.frac (-165573954544551647532941) (198130364968397742205000) := by simp only [q11EdgeS005G033082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165573954544551647532941 : Int) * (-165573954544551647532941 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (27414734423521255175023270068268407891680109481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04U * q11EdgeS005G033082P04U) = N3.frac (27414734423521255175023270068268407891680109481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04U ^ 2) = (q11EdgeS005G033082P04U * q11EdgeS005G033082P04U) := pow_two q11EdgeS005G033082P04U
  have hBridge8 : (q11EdgeS005G033082P04U ^ 2) = N3.frac (27414734423521255175023270068268407891680109481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((27414734423521255175023270068268407891680109481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (32478709158175128174509472568268407891680109481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P04U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P04LogArgument = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32478709158175128174509472568268407891680109481 : Int) * 39255641522510491257503812347741638262025000000 = (32478709158175128174509472568268407891680109481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P04U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P04AtanArgument_exact : q11EdgeS005G033082P04U / q11EdgeS005G033082Y = q11EdgeS005G033082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P04U = N3.frac (-165573954544551647532941) (198130364968397742205000) := by simp only [q11EdgeS005G033082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165573954544551647532941 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-165573954544551647532941 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04U / q11EdgeS005G033082Y) = N3.frac (-165573954544551647532941) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P04AtanArgument = N3.frac (-165573954544551647532941) (71161609977950000000000) := by simp only [q11EdgeS005G033082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-165573954544551647532941 : Int) * 71161609977950000000000 = (-165573954544551647532941 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P04U / q11EdgeS005G033082Y) = q11EdgeS005G033082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P04LogK : Int := 0
def q11EdgeS005G033082P04LogDown : Rat := ((909696466279 : Rat) / 1099511627776)
def q11EdgeS005G033082P04LogUp : Rat := ((113712058285 : Rat) / 137438953472)
def q11EdgeS005G033082P04LogY : Rat := ((-189815161497 : Rat) / 2009208094055)
theorem q11EdgeS005G033082P04LogK_exact : logRed q11EdgeS005G033082P04LogArgument = q11EdgeS005G033082P04LogK := by
  have hBridge1 : q11EdgeS005G033082P04LogArgument = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1329734195392198293845705882000265050717271079 : Int) * 32478709158175128174509472568268407891680109481 + (1100174357488407387109638554066866079176639131 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P04LogArgument.num = (32478709158175128174509472568268407891680109481 : Int) ∧ q11EdgeS005G033082P04LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-1329734195392198293845705882000265050717271079) (1100174357488407387109638554066866079176639131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 32478709158175128174509472568268407891680109481 := by decide +kernel
  have hInt6 : (32478709158175128174509472568268407891680109481 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 32478709158175128174509472568268407891680109481 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32478709158175128174509472568268407891680109481 : Int) * 1 * (39255641522510491257503812347741638262025000000 : Int) = (32478709158175128174509472568268407891680109481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P04LogArgument / pow2z (0 : Int)) = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (32478709158175128174509472568268407891680109481 : Int) * 3 ≤ (4 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 39255641522510491257503812347741638262025000000 ≤ (32478709158175128174509472568268407891680109481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (154 : Int) - 154 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 32478709158175128174509472568268407891680109481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G033082P04LogDown_exact : rdn (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK) = q11EdgeS005G033082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogArgument = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32478709158175128174509472568268407891680109481 : Int) * 1 * (39255641522510491257503812347741638262025000000 : Int) = (32478709158175128174509472568268407891680109481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK) = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39255641522510491257503812347741638262025000000 : Nat) := by decide +kernel
  have hInt17 : (909696466279 : Int) * 39255641522510491257503812347741638262025000000 ≤ (32478709158175128174509472568268407891680109481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (32478709158175128174509472568268407891680109481 : Int) * 1099511627776 < ((909696466279 : Int)+1) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK)) = N3.frac (909696466279) 1099511627776 := root129_rdn_cert (909696466279 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P04LogDown = N3.frac (909696466279) (1099511627776) := by simp only [q11EdgeS005G033082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (909696466279 : Int) * 1099511627776 = (909696466279 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK)) = q11EdgeS005G033082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P04LogUp_exact : rup (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK) = q11EdgeS005G033082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogArgument = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32478709158175128174509472568268407891680109481 : Int) * 1 * (39255641522510491257503812347741638262025000000 : Int) = (32478709158175128174509472568268407891680109481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK) = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39255641522510491257503812347741638262025000000 : Nat) := by decide +kernel
  have hInt17 : ((909696466280 : Int)-1) * 39255641522510491257503812347741638262025000000 < (32478709158175128174509472568268407891680109481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (32478709158175128174509472568268407891680109481 : Int) * 1099511627776 ≤ (909696466280 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK)) = N3.frac (909696466280) 1099511627776 := root129_rup_cert (909696466280 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P04LogUp = N3.frac (113712058285) (137438953472) := by simp only [q11EdgeS005G033082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (909696466280 : Int) * 137438953472 = (113712058285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082P04LogArgument / pow2z q11EdgeS005G033082P04LogK)) = q11EdgeS005G033082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P04LogY_exact : logCoordinate q11EdgeS005G033082P04LogDown = q11EdgeS005G033082P04LogY := by
  have hBridge1 : q11EdgeS005G033082P04LogDown = N3.frac (909696466279) (1099511627776) := by simp only [q11EdgeS005G033082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((909696466279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-189815161497 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P04LogDown - (1 : Rat)) = N3.frac (-189815161497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((909696466279 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2009208094055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P04LogDown + (1 : Rat)) = N3.frac (2009208094055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-189815161497 : Int) * 1099511627776 * (2009208094055 : Int) = (-189815161497 : Int) * 1099511627776 * (2009208094055 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P04LogDown - (1 : Rat)) / (q11EdgeS005G033082P04LogDown + (1 : Rat))) = N3.frac (-189815161497) (2009208094055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P04LogDown = ((q11EdgeS005G033082P04LogDown - (1 : Rat)) / (q11EdgeS005G033082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P04LogDown = N3.frac (-189815161497) (2009208094055) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-189815161497 : Int) * 2009208094055 = (-189815161497 : Int) * 2009208094055 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P04LogDown = q11EdgeS005G033082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P04LogH0 : Rat := ((82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668 : Rat) / 82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125)
def q11EdgeS005G033082P04LogH1 : Rat := ((20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181 : Rat) / 61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375)
def q11EdgeS005G033082P04LogH2 : Rat := ((1019645800444390887915866794094751044121854973139566912353057161293997704928 : Rat) / 5065709015211751333356240317312319799860394889669795305791058560802746828125)
def q11EdgeS005G033082P04LogH3 : Rat := ((180517188777248930756869240960357487242329240801367 : Rat) / 1254845915308878241117323241658937360043877393598125)
def q11EdgeS005G033082P04LogH4 : Rat := ((44730356977184572711302356 : Rat) / 399654799356396446907959475)
def q11EdgeS005G033082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P04LogP1 : Rat := ((36029795534132191281009 : Rat) / 4036917165216125726343025)
def q11EdgeS005G033082P04LogP2 : Rat := ((1298146166231371994808281088962386800404058081 : Rat) / 16296700198816600533991210930635550130439966150625)
def q11EdgeS005G033082P04LogP3 : Rat := ((46771940942733911913887124487190975009689968644053975490529428283729 : Rat) / 65788428768983783550081043081978179218966167398309029945338422867568140625)
def q11EdgeS005G033082P04LogP4 : Rat := ((1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561 : Rat) / 265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625)
def q11EdgeS005G033082P04LogP5 : Rat := ((60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049 : Rat) / 1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625)
def q11EdgeS005G033082P04LogP6 : Rat := ((2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441 : Rat) / 4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625)
theorem q11EdgeS005G033082P04LogH6_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 6 0 = q11EdgeS005G033082P04LogH6 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P04LogH5_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 5 1 = q11EdgeS005G033082P04LogH5 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36029795534132191281009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4036917165216125726343025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH6)) = q11EdgeS005G033082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 5 0 q11EdgeS005G033082P04LogH6 q11EdgeS005G033082P04LogH5 q11EdgeS005G033082P04LogH6_exact hBridge32
theorem q11EdgeS005G033082P04LogH4_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 4 2 = q11EdgeS005G033082P04LogH4 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH4 = N3.frac (44730356977184572711302356) (399654799356396446907959475) := by simp only [q11EdgeS005G033082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44406088817377382989773275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36029795534132191281009 : Int) * (1 : Int) * (44406088817377382989773275 : Int) = (36029795534132191281009 : Int) * 4036917165216125726343025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH5) = N3.frac (36029795534132191281009) (44406088817377382989773275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44406088817377382989773275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (399654799356396446907959475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44406088817377382989773275 + (36029795534132191281009 : Int) * 9) * (399654799356396446907959475 : Int) = (44730356977184572711302356 : Int) * 9 * 44406088817377382989773275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH5)) = N3.frac (44730356977184572711302356) (399654799356396446907959475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399654799356396446907959475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (399654799356396446907959475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44730356977184572711302356 : Int) * 399654799356396446907959475 = (44730356977184572711302356 : Int) * 399654799356396446907959475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH5)) = q11EdgeS005G033082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 4 1 q11EdgeS005G033082P04LogH5 q11EdgeS005G033082P04LogH4 q11EdgeS005G033082P04LogH5_exact hBridge32
theorem q11EdgeS005G033082P04LogH3_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 3 3 = q11EdgeS005G033082P04LogH3 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH3 = N3.frac (180517188777248930756869240960357487242329240801367) (1254845915308878241117323241658937360043877393598125) := by simp only [q11EdgeS005G033082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P04LogH4 = N3.frac (44730356977184572711302356) (399654799356396446907959475) := by simp only [q11EdgeS005G033082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (399654799356396446907959475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (179263702186982605873903320236991051434839627656875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36029795534132191281009 : Int) * (44730356977184572711302356 : Int) * (179263702186982605873903320236991051434839627656875 : Int) = (179069512895189268995131531909490829641373306356 : Int) * 4036917165216125726343025 * 399654799356396446907959475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH4) = N3.frac (179069512895189268995131531909490829641373306356) (179263702186982605873903320236991051434839627656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (179263702186982605873903320236991051434839627656875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1254845915308878241117323241658937360043877393598125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 179263702186982605873903320236991051434839627656875 + (179069512895189268995131531909490829641373306356 : Int) * 7) * (1254845915308878241117323241658937360043877393598125 : Int) = (180517188777248930756869240960357487242329240801367 : Int) * 7 * 179263702186982605873903320236991051434839627656875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH4)) = N3.frac (180517188777248930756869240960357487242329240801367) (1254845915308878241117323241658937360043877393598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1254845915308878241117323241658937360043877393598125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1254845915308878241117323241658937360043877393598125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (180517188777248930756869240960357487242329240801367 : Int) * 1254845915308878241117323241658937360043877393598125 = (180517188777248930756869240960357487242329240801367 : Int) * 1254845915308878241117323241658937360043877393598125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH4)) = q11EdgeS005G033082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 3 2 q11EdgeS005G033082P04LogH4 q11EdgeS005G033082P04LogH3 q11EdgeS005G033082P04LogH4_exact hBridge32
theorem q11EdgeS005G033082P04LogH2_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 2 4 = q11EdgeS005G033082P04LogH2 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH2 = N3.frac (1019645800444390887915866794094751044121854973139566912353057161293997704928) (5065709015211751333356240317312319799860394889669795305791058560802746828125) := by simp only [q11EdgeS005G033082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P04LogH3 = N3.frac (180517188777248930756869240960357487242329240801367) (1254845915308878241117323241658937360043877393598125) := by simp only [q11EdgeS005G033082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1254845915308878241117323241658937360043877393598125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36029795534132191281009 : Int) * (180517188777248930756869240960357487242329240801367 : Int) * (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) = (6503997402040621244618730632287084149775995205607851194845449133448339303 : Int) * 4036917165216125726343025 * 1254845915308878241117323241658937360043877393598125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH3) = N3.frac (6503997402040621244618730632287084149775995205607851194845449133448339303) (5065709015211751333356240317312319799860394889669795305791058560802746828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5065709015211751333356240317312319799860394889669795305791058560802746828125 + (6503997402040621244618730632287084149775995205607851194845449133448339303 : Int) * 5) * (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) = (1019645800444390887915866794094751044121854973139566912353057161293997704928 : Int) * 5 * 5065709015211751333356240317312319799860394889669795305791058560802746828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH3)) = N3.frac (1019645800444390887915866794094751044121854973139566912353057161293997704928) (5065709015211751333356240317312319799860394889669795305791058560802746828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1019645800444390887915866794094751044121854973139566912353057161293997704928 : Int) * 5065709015211751333356240317312319799860394889669795305791058560802746828125 = (1019645800444390887915866794094751044121854973139566912353057161293997704928 : Int) * 5065709015211751333356240317312319799860394889669795305791058560802746828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH3)) = q11EdgeS005G033082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 2 3 q11EdgeS005G033082P04LogH3 q11EdgeS005G033082P04LogH2 q11EdgeS005G033082P04LogH3_exact hBridge32
theorem q11EdgeS005G033082P04LogH1_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 1 5 = q11EdgeS005G033082P04LogH1 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH1 = N3.frac (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181) (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375) := by simp only [q11EdgeS005G033082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P04LogH2 = N3.frac (1019645800444390887915866794094751044121854973139566912353057161293997704928) (5065709015211751333356240317312319799860394889669795305791058560802746828125) := by simp only [q11EdgeS005G033082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5065709015211751333356240317312319799860394889669795305791058560802746828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20449847677498395107692493232419246922359912554121338895508034575389270920138103929467075074467578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36029795534132191281009 : Int) * (1019645800444390887915866794094751044121854973139566912353057161293997704928 : Int) * (20449847677498395107692493232419246922359912554121338895508034575389270920138103929467075074467578125 : Int) = (36737629707247958313317583198556284112071438440065066185784984977924617622649958880229138312112352 : Int) * 4036917165216125726343025 * 5065709015211751333356240317312319799860394889669795305791058560802746828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH2) = N3.frac (36737629707247958313317583198556284112071438440065066185784984977924617622649958880229138312112352) (20449847677498395107692493232419246922359912554121338895508034575389270920138103929467075074467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20449847677498395107692493232419246922359912554121338895508034575389270920138103929467075074467578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20449847677498395107692493232419246922359912554121338895508034575389270920138103929467075074467578125 + (36737629707247958313317583198556284112071438440065066185784984977924617622649958880229138312112352 : Int) * 3) * (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 : Int) = (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181 : Int) * 3 * 20449847677498395107692493232419246922359912554121338895508034575389270920138103929467075074467578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH2)) = N3.frac (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181) (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181 : Int) * 61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 = (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181 : Int) * 61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH2)) = q11EdgeS005G033082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 1 4 q11EdgeS005G033082P04LogH2 q11EdgeS005G033082P04LogH1 q11EdgeS005G033082P04LogH2_exact hBridge32
theorem q11EdgeS005G033082P04LogH0_exact : hsum (q11EdgeS005G033082P04LogY ^ 2) 0 6 = q11EdgeS005G033082P04LogH0 := by
  have hBridge1 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge8 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P04LogH0 = N3.frac (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668) (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125) := by simp only [q11EdgeS005G033082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P04LogH1 = N3.frac (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181) (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375) := by simp only [q11EdgeS005G033082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (36029795534132191281009 : Int) * (20560060566620138982632445982014915774696126869441534094065389530323044773006053806107762489403915181 : Int) * (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) = (246924926128232551244944649454636352579300736259634769605016056297309416095453180438800698246599756914093874663532124032543 : Int) * 4036917165216125726343025 * 61349543032495185323077479697257740767079737662364016686524103726167812760414311788401225223402734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH1) = N3.frac (246924926128232551244944649454636352579300736259634769605016056297309416095453180438800698246599756914093874663532124032543) (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 + (246924926128232551244944649454636352579300736259634769605016056297309416095453180438800698246599756914093874663532124032543 : Int) * 1) * (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) = (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668 : Int) * 1 * 82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH1)) = N3.frac (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668) (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668 : Int) * 82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 = (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668 : Int) * 82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P04LogY ^ 2) * q11EdgeS005G033082P04LogH1)) = q11EdgeS005G033082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 0 5 q11EdgeS005G033082P04LogH1 q11EdgeS005G033082P04LogH0 q11EdgeS005G033082P04LogH1_exact hBridge32
theorem q11EdgeS005G033082P04LogP0_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P04LogP0 := by
  have hBridge1 : q11EdgeS005G033082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P04LogP1_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P04LogP1 := by
  have hBridge1 : q11EdgeS005G033082P04LogP1 = N3.frac (36029795534132191281009) (4036917165216125726343025) := by simp only [q11EdgeS005G033082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge10 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (36029795534132191281009 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 1 * 4036917165216125726343025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogP0 * (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36029795534132191281009 : Int) * 4036917165216125726343025 = (36029795534132191281009 : Int) * 4036917165216125726343025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P04LogP0 * (q11EdgeS005G033082P04LogY ^ 2)) = q11EdgeS005G033082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 0 q11EdgeS005G033082P04LogP0 q11EdgeS005G033082P04LogP1 q11EdgeS005G033082P04LogP0_exact hBridge19
theorem q11EdgeS005G033082P04LogP2_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P04LogP2 := by
  have hBridge1 : q11EdgeS005G033082P04LogP2 = N3.frac (1298146166231371994808281088962386800404058081) (16296700198816600533991210930635550130439966150625) := by simp only [q11EdgeS005G033082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P04LogP1 = N3.frac (36029795534132191281009) (4036917165216125726343025) := by simp only [q11EdgeS005G033082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge10 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge9.trans hBridge8
  have hInt11 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16296700198816600533991210930635550130439966150625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36029795534132191281009 : Int) * (36029795534132191281009 : Int) * (16296700198816600533991210930635550130439966150625 : Int) = (1298146166231371994808281088962386800404058081 : Int) * 4036917165216125726343025 * 4036917165216125726343025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogP1 * (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (1298146166231371994808281088962386800404058081) (16296700198816600533991210930635550130439966150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16296700198816600533991210930635550130439966150625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16296700198816600533991210930635550130439966150625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1298146166231371994808281088962386800404058081 : Int) * 16296700198816600533991210930635550130439966150625 = (1298146166231371994808281088962386800404058081 : Int) * 16296700198816600533991210930635550130439966150625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P04LogP1 * (q11EdgeS005G033082P04LogY ^ 2)) = q11EdgeS005G033082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 1 q11EdgeS005G033082P04LogP1 q11EdgeS005G033082P04LogP2 q11EdgeS005G033082P04LogP1_exact hBridge19
theorem q11EdgeS005G033082P04LogP3_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P04LogP3 := by
  have hBridge1 : q11EdgeS005G033082P04LogP3 = N3.frac (46771940942733911913887124487190975009689968644053975490529428283729) (65788428768983783550081043081978179218966167398309029945338422867568140625) := by simp only [q11EdgeS005G033082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P04LogP2 = N3.frac (1298146166231371994808281088962386800404058081) (16296700198816600533991210930635550130439966150625) := by simp only [q11EdgeS005G033082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge10 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge9.trans hBridge8
  have hInt11 : (16296700198816600533991210930635550130439966150625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65788428768983783550081043081978179218966167398309029945338422867568140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1298146166231371994808281088962386800404058081 : Int) * (36029795534132191281009 : Int) * (65788428768983783550081043081978179218966167398309029945338422867568140625 : Int) = (46771940942733911913887124487190975009689968644053975490529428283729 : Int) * 16296700198816600533991210930635550130439966150625 * 4036917165216125726343025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogP2 * (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (46771940942733911913887124487190975009689968644053975490529428283729) (65788428768983783550081043081978179218966167398309029945338422867568140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65788428768983783550081043081978179218966167398309029945338422867568140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (65788428768983783550081043081978179218966167398309029945338422867568140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46771940942733911913887124487190975009689968644053975490529428283729 : Int) * 65788428768983783550081043081978179218966167398309029945338422867568140625 = (46771940942733911913887124487190975009689968644053975490529428283729 : Int) * 65788428768983783550081043081978179218966167398309029945338422867568140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P04LogP2 * (q11EdgeS005G033082P04LogY ^ 2)) = q11EdgeS005G033082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 2 q11EdgeS005G033082P04LogP2 q11EdgeS005G033082P04LogP3 q11EdgeS005G033082P04LogP2_exact hBridge19
theorem q11EdgeS005G033082P04LogP4_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P04LogP4 := by
  have hBridge1 : q11EdgeS005G033082P04LogP4 = N3.frac (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561) (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625) := by simp only [q11EdgeS005G033082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P04LogP3 = N3.frac (46771940942733911913887124487190975009689968644053975490529428283729) (65788428768983783550081043081978179218966167398309029945338422867568140625) := by simp only [q11EdgeS005G033082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge10 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge9.trans hBridge8
  have hInt11 : (65788428768983783550081043081978179218966167398309029945338422867568140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46771940942733911913887124487190975009689968644053975490529428283729 : Int) * (36029795534132191281009 : Int) * (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 : Int) = (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561 : Int) * 65788428768983783550081043081978179218966167398309029945338422867568140625 * 4036917165216125726343025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogP3 * (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561) (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561 : Int) * 265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 = (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561 : Int) * 265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P04LogP3 * (q11EdgeS005G033082P04LogY ^ 2)) = q11EdgeS005G033082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 3 q11EdgeS005G033082P04LogP3 q11EdgeS005G033082P04LogP4 q11EdgeS005G033082P04LogP3_exact hBridge19
theorem q11EdgeS005G033082P04LogP5_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P04LogP5 := by
  have hBridge1 : q11EdgeS005G033082P04LogP5 = N3.frac (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049) (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625) := by simp only [q11EdgeS005G033082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P04LogP4 = N3.frac (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561) (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625) := by simp only [q11EdgeS005G033082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge10 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge9.trans hBridge8
  have hInt11 : (265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1685183468901208892013817001355217937491826466174690584926617192243704583338724532821402561 : Int) * (36029795534132191281009 : Int) * (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 : Int) = (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049 : Int) * 265582437370109027372629782239210998991687176027549855785818630849211310651144206876195780187890625 * 4036917165216125726343025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogP4 * (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049) (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049 : Int) * 1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 = (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049 : Int) * 1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P04LogP4 * (q11EdgeS005G033082P04LogY ^ 2)) = q11EdgeS005G033082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 4 q11EdgeS005G033082P04LogP4 q11EdgeS005G033082P04LogP5 q11EdgeS005G033082P04LogP4_exact hBridge19
theorem q11EdgeS005G033082P04LogP6_exact : (q11EdgeS005G033082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P04LogP6 := by
  have hBridge1 : q11EdgeS005G033082P04LogP6 = N3.frac (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441) (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625) := by simp only [q11EdgeS005G033082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P04LogP5 = N3.frac (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049) (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625) := by simp only [q11EdgeS005G033082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge10 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge9.trans hBridge8
  have hInt11 : (1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60716815822010170586169753178825511210976549720687288329651641787225507869296566109692117006083798843550663264049 : Int) * (36029795534132191281009 : Int) * (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 : Int) = (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441 : Int) * 1072134300199329787702589778930628151216507367092861537528013296591735308057293602517766559218983335880029460235669931640625 * 4036917165216125726343025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P04LogP5 * (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441) (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441 : Int) * 4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 = (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441 : Int) * 4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P04LogP5 * (q11EdgeS005G033082P04LogY ^ 2)) = q11EdgeS005G033082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04LogY ^ 2) 5 q11EdgeS005G033082P04LogP5 q11EdgeS005G033082P04LogP6 q11EdgeS005G033082P04LogP5_exact hBridge19
def q11EdgeS005G033082P04LogPositive : QI := ⟨((-208368883021 : Rat) / 1099511627776), ((-208368883019 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082P04LogPositive_exact : logPos q11EdgeS005G033082P04LogArgument q11EdgeS005G033082P04LogK = q11EdgeS005G033082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P04LogArgument q11EdgeS005G033082P04LogK q11EdgeS005G033082P04LogDown q11EdgeS005G033082P04LogUp q11EdgeS005G033082P04LogY q11EdgeS005G033082P04LogH0 q11EdgeS005G033082P04LogP6 q11EdgeS005G033082P04LogPositive
    q11EdgeS005G033082P04LogDown_exact q11EdgeS005G033082P04LogUp_exact q11EdgeS005G033082P04LogY_exact q11EdgeS005G033082P04LogH0_exact q11EdgeS005G033082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P04LogDown = N3.frac (909696466279) (1099511627776) := by simp only [q11EdgeS005G033082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P04LogUp = N3.frac (113712058285) (137438953472) := by simp only [q11EdgeS005G033082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P04LogY = N3.frac (-189815161497) (2009208094055) := by simp only [q11EdgeS005G033082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P04LogH0 = N3.frac (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668) (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125) := by simp only [q11EdgeS005G033082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P04LogP6 = N3.frac (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441) (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625) := by simp only [q11EdgeS005G033082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (909696466279 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2009208094055 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-189815161497 : Int) * 1 < (0 : Int) * 2009208094055 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082P04LogY) = N3.frac (189815161497) (2009208094055) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-189815161497) (2009208094055))
  have hInt18 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-189815161497 : Int) * (82801266041476626204344357627113003996250368002409973159262039893860928136507060574306825758108316619676362312810116860360668 : Int) * (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) = (-15716935685818947703328326365991178559417069984823130340428759403794868813089398964392811700104769576382677840279536763744802794086799996 : Int) * 2009208094055 * 82554341115348393653099412977658367643671067266150338389657023837563618720411607393868025059861716862762268438146584736328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0) = N3.frac (-15716935685818947703328326365991178559417069984823130340428759403794868813089398964392811700104769576382677840279536763744802794086799996) (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15716935685818947703328326365991178559417069984823130340428759403794868813089398964392811700104769576382677840279536763744802794086799996 : Int) * (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) = (-31433871371637895406656652731982357118834139969646260680857518807589737626178797928785623400209539152765355680559073527489605588173599992 : Int) * 1 * 165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) = N3.frac (-31433871371637895406656652731982357118834139969646260680857518807589737626178797928785623400209539152765355680559073527489605588173599992) (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8696088431514266918456816690110348878466988662173146913698540377000480445284302318379510125978340358853410377421482374062640637603375446619740496919349365234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189815161497 : Int) * (2187614459550588816750456179035542099285948117086216089439689676833344568086636607437723714634568562960739383189300557912032234526145441 : Int) * (8696088431514266918456816690110348878466988662173146913698540377000480445284302318379510125978340358853410377421482374062640637603375446619740496919349365234375 : Int) = (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * 2009208094055 * 4328117359891653145840241556925131316356376593301513049283464194172159210207140227565755273859763685976432949156125867099485074497666127519775390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) = N3.frac (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177) (8696088431514266918456816690110348878466988662173146913698540377000480445284302318379510125978340358853410377421482374062640637603375446619740496919349365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2009208094055 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-189815161497 : Int) * (-189815161497 : Int) * (4036917165216125726343025 : Int) = (36029795534132191281009 : Int) * 2009208094055 * 2009208094055 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) = N3.frac (36029795534132191281009) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082P04LogY ^ 2) = (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogY) := pow_two q11EdgeS005G033082P04LogY
  have hBridge39 : (q11EdgeS005G033082P04LogY ^ 2) = N3.frac (36029795534132191281009) (4036917165216125726343025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4036917165216125726343025 - (36029795534132191281009 : Int) * 1) * (4036917165216125726343025 : Int) = (4000887369681993535062016 : Int) * 1 * 4036917165216125726343025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2)) = N3.frac (4000887369681993535062016) (4036917165216125726343025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8696088431514266918456816690110348878466988662173146913698540377000480445284302318379510125978340358853410377421482374062640637603375446619740496919349365234375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4036917165216125726343025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8618475174835660503536257544776074271313177671779977575528869477325882687000364152481038201194249817709295216241318054432547005631827137499927622451200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4000887369681993535062016 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * 4036917165216125726343025 * (8618475174835660503536257544776074271313177671779977575528869477325882687000364152481038201194249817709295216241318054432547005631827137499927622451200000000000 : Int) = (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * 8696088431514266918456816690110348878466988662173146913698540377000480445284302318379510125978340358853410377421482374062640637603375446619740496919349365234375 * (4000887369681993535062016 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))) = N3.frac (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177) (8618475174835660503536257544776074271313177671779977575528869477325882687000364152481038201194249817709295216241318054432547005631827137499927622451200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8618475174835660503536257544776074271313177671779977575528869477325882687000364152481038201194249817709295216241318054432547005631827137499927622451200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * (4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 : Int) = (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * 1 * 8618475174835660503536257544776074271313177671779977575528869477325882687000364152481038201194249817709295216241318054432547005631827137499927622451200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2)))) = N3.frac (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177) (4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G033082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G033082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G033082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G033082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((113712058285 : Int) * 1099511627776 - (909696466279 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082P04LogUp - q11EdgeS005G033082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (909696466279 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (909696466279 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (909696466279 : Int) = (1 : Int) * 1099511627776 * (909696466279 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P04LogUp - q11EdgeS005G033082P04LogDown) / q11EdgeS005G033082P04LogDown) = N3.frac (1) (909696466279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31433871371637895406656652731982357118834139969646260680857518807589737626178797928785623400209539152765355680559073527489605588173599992 : Int) * 4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 - (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * 165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875) * (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 : Int) = (-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113 : Int) * 165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 * 4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) = N3.frac (-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113) (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113 : Int) * 1 + (0 : Int) * 66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000) * (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 : Int) = (-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113 : Int) * 66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogK : Rat) * L2.lo)) = N3.frac (-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113) (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31433871371637895406656652731982357118834139969646260680857518807589737626178797928785623400209539152765355680559073527489605588173599992 : Int) * 4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 + (415242391932767390292929978372052969278904650227483172089634492249685038746012639928343718263427374117311958490605252322544599716050076152325285177 : Int) * 165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875) * (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) = (-62881689475465255151653052126215986280206360359099772247827309361545513738048757376343274167134251054618248857914937409541296848440503706805046184324383801593307 : Int) * 165868850368335468919049730392280301150262826445169620812976086789814900284046923616932520324731737419690631371176781174785386750341796875 * 4309237587417830251768128772388037135656588835889988787764434738662941343500182076240519100597124908854647608120659027216273502815913568749963811225600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) = N3.frac (-62881689475465255151653052126215986280206360359099772247827309361545513738048757376343274167134251054618248857914937409541296848440503706805046184324383801593307) (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (909696466279 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-62881689475465255151653052126215986280206360359099772247827309361545513738048757376343274167134251054618248857914937409541296848440503706805046184324383801593307 : Int) * 909696466279 + (1 : Int) * 331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000) * (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) = (-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307 : Int) * 331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 * 909696466279 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogUp - q11EdgeS005G033082P04LogDown) / q11EdgeS005G033082P04LogDown)) = N3.frac (-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307) (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307 : Int) * 1 + (0 : Int) * 331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000) * (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Int) = (-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307 : Int) * 331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogUp - q11EdgeS005G033082P04LogDown) / q11EdgeS005G033082P04LogDown)) + ((q11EdgeS005G033082P04LogK : Rat) * L2.hi)) = N3.frac (-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307) (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 : Nat) := by decide +kernel
  have hInt114 : (-208368883021 : Int) * 66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 ≤ (-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-12576337895105840496002139660864219499375131303273744712792468354009463489971041774462032022736643197446163334705800690229770011459635115032263579210368379102113 : Int) * 1099511627776 < ((-208368883021 : Int)+1) * 66362258846234585877229183094775771889111468072705827331572294975409296689902803974103994149195723596361573165058149019130611943365068958749442692874240000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogK : Rat) * L2.lo))) = N3.frac (-208368883021) 1099511627776 := root129_rdn_cert (-208368883021 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 : Nat) := by decide +kernel
  have hInt118 : ((-208368883019 : Int)-1) * 331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 < (-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-62881689475100505692321407509018345031728940253215402316877407302760513686750293313565171051632613828821856864473232097194777341404214838498394160311583801593307 : Int) * 1099511627776 ≤ (-208368883019 : Int) * 331811294231172929386145915473878859445557340363529136657861474877046483449514019870519970745978617981807865825290745095653059716825344793747213464371200000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogUp - q11EdgeS005G033082P04LogDown) / q11EdgeS005G033082P04LogDown)) + ((q11EdgeS005G033082P04LogK : Rat) * L2.hi))) = N3.frac (-208368883019) 1099511627776 := root129_rup_cert (-208368883019 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082P04LogPositive.lo = N3.frac (-208368883021) (1099511627776) := by simp only [q11EdgeS005G033082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082P04LogPositive.hi = N3.frac (-208368883019) (1099511627776) := by simp only [q11EdgeS005G033082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-208368883021 : Int) * 1099511627776 = (-208368883021 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogK : Rat) * L2.lo))) = q11EdgeS005G033082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-208368883019 : Int) * 1099511627776 = (-208368883019 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082P04LogY * q11EdgeS005G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P04LogY) * q11EdgeS005G033082P04LogP6) / ((1 : Rat) - (q11EdgeS005G033082P04LogY ^ 2))))) + ((q11EdgeS005G033082P04LogUp - q11EdgeS005G033082P04LogDown) / q11EdgeS005G033082P04LogDown)) + ((q11EdgeS005G033082P04LogK : Rat) * L2.hi))) = q11EdgeS005G033082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082P04LogValue : QI := ⟨((-208368883021 : Rat) / 1099511627776), ((-208368883019 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082P04LogValue_exact : logI q11EdgeS005G033082P04LogArgument = q11EdgeS005G033082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P04LogArgument q11EdgeS005G033082P04LogK q11EdgeS005G033082P04LogPositive q11EdgeS005G033082P04LogValue q11EdgeS005G033082P04LogK_exact q11EdgeS005G033082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P04LogArgument = N3.frac (32478709158175128174509472568268407891680109481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (32478709158175128174509472568268407891680109481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P04LogPositive.lo = N3.frac (-208368883021) (1099511627776) := by simp only [q11EdgeS005G033082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P04LogPositive.hi = N3.frac (-208368883019) (1099511627776) := by simp only [q11EdgeS005G033082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P04LogValue.lo = N3.frac (-208368883021) (1099511627776) := by simp only [q11EdgeS005G033082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P04LogValue.hi = N3.frac (-208368883019) (1099511627776) := by simp only [q11EdgeS005G033082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-208368883021 : Int) * 1099511627776 = (-208368883021 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P04LogPositive.lo = q11EdgeS005G033082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-208368883019 : Int) * 1099511627776 = (-208368883019 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P04LogPositive.hi = q11EdgeS005G033082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P04AtanMagnitude : Rat := ((165573954544551647532941 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082P04AtanReduced : Rat := ((71161609977950000000000 : Rat) / 165573954544551647532941)
def q11EdgeS005G033082P04AtanRatio : Rat := ((-23250734588651647532941 : Rat) / 402309519067053295065882)
def q11EdgeS005G033082P04AtanDown : Rat := ((-15886060249 : Rat) / 274877906944)
def q11EdgeS005G033082P04AtanUp : Rat := ((-63544240995 : Rat) / 1099511627776)
def q11EdgeS005G033082P04AtanIndex : Nat := 2
theorem q11EdgeS005G033082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P04AtanArgument = q11EdgeS005G033082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P04AtanArgument = N3.frac (-165573954544551647532941) (71161609977950000000000) := by simp only [q11EdgeS005G033082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-165573954544551647532941 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P04AtanArgument) = N3.frac (165573954544551647532941) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-165573954544551647532941) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082P04AtanMagnitude = N3.frac (165573954544551647532941) (71161609977950000000000) := by simp only [q11EdgeS005G033082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (165573954544551647532941 : Int) * 71161609977950000000000 = (165573954544551647532941 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P04AtanArgument) = q11EdgeS005G033082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P04AtanMagnitude = q11EdgeS005G033082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P04AtanMagnitude = N3.frac (165573954544551647532941) (71161609977950000000000) := by simp only [q11EdgeS005G033082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (165573954544551647532941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (165573954544551647532941 : Int) = (71161609977950000000000 : Int) * 1 * (165573954544551647532941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P04AtanMagnitude) = N3.frac (71161609977950000000000) (165573954544551647532941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P04AtanReduced = N3.frac (71161609977950000000000) (165573954544551647532941) := by simp only [q11EdgeS005G033082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 165573954544551647532941 = (71161609977950000000000 : Int) * 165573954544551647532941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P04AtanMagnitude) = q11EdgeS005G033082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P04AtanIndex_exact : atIdx q11EdgeS005G033082P04AtanReduced = q11EdgeS005G033082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P04AtanReduced = N3.frac (71161609977950000000000) (165573954544551647532941) := by simp only [q11EdgeS005G033082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (165573954544551647532941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 165573954544551647532941 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (165573954544551647532941 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 165573954544551647532941 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (165573954544551647532941 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (71161609977950000000000 : Int) * 8 < (5 : Int) * 165573954544551647532941 := by decide +kernel
  have hBridge37 : q11EdgeS005G033082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G033082P04AtanIndex]
theorem q11EdgeS005G033082P04AtanRatio_exact : (q11EdgeS005G033082P04AtanReduced - (q11EdgeS005G033082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P04AtanReduced * ((q11EdgeS005G033082P04AtanIndex : Rat) / 4)) = q11EdgeS005G033082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P04AtanReduced = N3.frac (71161609977950000000000) (165573954544551647532941) := by simp only [q11EdgeS005G033082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G033082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G033082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G033082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (331147909089103295065882 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 2 - (1 : Int) * 165573954544551647532941) * (331147909089103295065882 : Int) = (-23250734588651647532941 : Int) * 165573954544551647532941 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P04AtanReduced - ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-23250734588651647532941) (331147909089103295065882) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (165573954544551647532941 : Int) = (35580804988975000000000 : Int) * 165573954544551647532941 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P04AtanReduced * ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (35580804988975000000000) (165573954544551647532941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 165573954544551647532941 + (35580804988975000000000 : Int) * 1) * (165573954544551647532941 : Int) = (201154759533526647532941 : Int) * 1 * 165573954544551647532941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P04AtanReduced * ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (201154759533526647532941) (165573954544551647532941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (331147909089103295065882 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (165573954544551647532941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (402309519067053295065882 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (201154759533526647532941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-23250734588651647532941 : Int) * 165573954544551647532941 * (402309519067053295065882 : Int) = (-23250734588651647532941 : Int) * 331147909089103295065882 * (201154759533526647532941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P04AtanReduced - ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P04AtanReduced * ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23250734588651647532941) (402309519067053295065882) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P04AtanRatio = N3.frac (-23250734588651647532941) (402309519067053295065882) := by simp only [q11EdgeS005G033082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (402309519067053295065882 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (402309519067053295065882 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-23250734588651647532941 : Int) * 402309519067053295065882 = (-23250734588651647532941 : Int) * 402309519067053295065882 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P04AtanReduced - ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P04AtanReduced * ((q11EdgeS005G033082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P04AtanDown_exact : rdn q11EdgeS005G033082P04AtanRatio = q11EdgeS005G033082P04AtanDown := by
  have hBridge1 : q11EdgeS005G033082P04AtanRatio = N3.frac (-23250734588651647532941) (402309519067053295065882) := by simp only [q11EdgeS005G033082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (402309519067053295065882 : Nat) := by decide +kernel
  have hInt3 : (-63544240996 : Int) * 402309519067053295065882 ≤ (-23250734588651647532941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-23250734588651647532941 : Int) * 1099511627776 < ((-63544240996 : Int)+1) * 402309519067053295065882 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P04AtanRatio) = N3.frac (-63544240996) 1099511627776 := root129_rdn_cert (-63544240996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63544240996 : Int) * 274877906944 = (-15886060249 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P04AtanRatio) = q11EdgeS005G033082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P04AtanUp_exact : rup q11EdgeS005G033082P04AtanRatio = q11EdgeS005G033082P04AtanUp := by
  have hBridge1 : q11EdgeS005G033082P04AtanRatio = N3.frac (-23250734588651647532941) (402309519067053295065882) := by simp only [q11EdgeS005G033082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (402309519067053295065882 : Nat) := by decide +kernel
  have hInt3 : ((-63544240995 : Int)-1) * 402309519067053295065882 < (-23250734588651647532941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-23250734588651647532941 : Int) * 1099511627776 ≤ (-63544240995 : Int) * 402309519067053295065882 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P04AtanRatio) = N3.frac (-63544240995) 1099511627776 := root129_rup_cert (-63544240995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P04AtanUp = N3.frac (-63544240995) (1099511627776) := by simp only [q11EdgeS005G033082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63544240995 : Int) * 1099511627776 = (-63544240995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P04AtanRatio) = q11EdgeS005G033082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P04AtanH0 : Rat := ((8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G033082P04AtanH1 : Rat := ((37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G033082P04AtanH2 : Rat := ((298220559903989449029442884357204193195943292582045408070251843712568533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G033082P04AtanH3 : Rat := ((563725839267016077115489805467642705447582457695 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G033082P04AtanH4 : Rat := ((828865198792943836132487 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G033082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P04AtanP1 : Rat := ((252366910234857942001 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G033082P04AtanP2 : Rat := ((63689057381488846278661426740945079884001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G033082P04AtanP3 : Rat := ((16073010627136912279410851593145950335469280830233018665826001 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G033082P04AtanP4 : Rat := ((4056296030142578896545550817834919155088935856063812351010877895160623343615768001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G033082P04AtanP5 : Rat := ((1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G033082P04AtanP6 : Rat := ((258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G033082P04AtanH6_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 6 0 = q11EdgeS005G033082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P04AtanH5_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 5 1 = q11EdgeS005G033082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-252366910234857942001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH6)) = q11EdgeS005G033082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P04AtanDown ^ 2) 5 0 q11EdgeS005G033082P04AtanH6 q11EdgeS005G033082P04AtanH5 q11EdgeS005G033082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_01fab2f08f6d7abc : q11EdgeS005G033082P04AtanH4 = N3.frac (828865198792943836132487) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanH4_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 4 2 = q11EdgeS005G033082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH4 = N3.frac (828865198792943836132487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_01fab2f08f6d7abc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-252366910234857942001 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-252366910234857942001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH5) = N3.frac (-252366910234857942001) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-252366910234857942001 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828865198792943836132487 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH5)) = N3.frac (828865198792943836132487) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828865198792943836132487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828865198792943836132487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH5)) = q11EdgeS005G033082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P04AtanDown ^ 2) 4 1 q11EdgeS005G033082P04AtanH5 q11EdgeS005G033082P04AtanH4 q11EdgeS005G033082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0165223f39c2a1f8 : q11EdgeS005G033082P04AtanH3 = N3.frac (563725839267016077115489805467642705447582457695) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanH3_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 3 3 = q11EdgeS005G033082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH3 = N3.frac (563725839267016077115489805467642705447582457695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0165223f39c2a1f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P04AtanH4 = N3.frac (828865198792943836132487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_01fab2f08f6d7abc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-252366910234857942001 : Int) * (828865198792943836132487 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-209178149220576540513062633479624079997886487 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH4) = N3.frac (-209178149220576540513062633479624079997886487) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-209178149220576540513062633479624079997886487 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563725839267016077115489805467642705447582457695 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH4)) = N3.frac (563725839267016077115489805467642705447582457695) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563725839267016077115489805467642705447582457695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563725839267016077115489805467642705447582457695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH4)) = q11EdgeS005G033082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P04AtanDown ^ 2) 3 2 q11EdgeS005G033082P04AtanH4 q11EdgeS005G033082P04AtanH3 q11EdgeS005G033082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_347bb1b93993c694 : q11EdgeS005G033082P04AtanH2 = N3.frac (298220559903989449029442884357204193195943292582045408070251843712568533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanH2_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 2 4 = q11EdgeS005G033082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH2 = N3.frac (298220559903989449029442884357204193195943292582045408070251843712568533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_347bb1b93993c694
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P04AtanH3 = N3.frac (563725839267016077115489805467642705447582457695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0165223f39c2a1f8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-252366910234857942001 : Int) * (563725839267016077115489805467642705447582457695 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-142265748275369002764995785533894342669072955016891920044997346147695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH3) = N3.frac (-142265748275369002764995785533894342669072955016891920044997346147695) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-142265748275369002764995785533894342669072955016891920044997346147695 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298220559903989449029442884357204193195943292582045408070251843712568533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH3)) = N3.frac (298220559903989449029442884357204193195943292582045408070251843712568533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298220559903989449029442884357204193195943292582045408070251843712568533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298220559903989449029442884357204193195943292582045408070251843712568533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH3)) = q11EdgeS005G033082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P04AtanDown ^ 2) 2 3 q11EdgeS005G033082P04AtanH3 q11EdgeS005G033082P04AtanH2 q11EdgeS005G033082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a211086836f65639 : q11EdgeS005G033082P04AtanH1 = N3.frac (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanH1_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 1 5 = q11EdgeS005G033082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH1 = N3.frac (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a211086836f65639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P04AtanH2 = N3.frac (298220559903989449029442884357204193195943292582045408070251843712568533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_347bb1b93993c694
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-252366910234857942001 : Int) * (298220559903989449029442884357204193195943292582045408070251843712568533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-75261001271479180885599899895387801151609645856283569752097514702055433680552767038051654533 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH2) = N3.frac (-75261001271479180885599899895387801151609645856283569752097514702055433680552767038051654533) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-75261001271479180885599899895387801151609645856283569752097514702055433680552767038051654533 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH2)) = N3.frac (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH2)) = q11EdgeS005G033082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P04AtanDown ^ 2) 1 4 q11EdgeS005G033082P04AtanH2 q11EdgeS005G033082P04AtanH1 q11EdgeS005G033082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc4193e075633494 : q11EdgeS005G033082P04AtanH0 = N3.frac (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanH0_exact : hsum (-q11EdgeS005G033082P04AtanDown ^ 2) 0 6 = q11EdgeS005G033082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge8 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (-252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P04AtanH0 = N3.frac (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cc4193e075633494
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P04AtanH1 = N3.frac (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a211086836f65639
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-252366910234857942001 : Int) * (37569163841389823693355276421909920615079526269090218342003777989366910985945909563231131853947 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9481213798758696413424056218998912082957162390256988540705363077905289854917836998657904516107704100881868128927947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH1) = N3.frac (-9481213798758696413424056218998912082957162390256988540705363077905289854917836998657904516107704100881868128927947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9481213798758696413424056218998912082957162390256988540705363077905289854917836998657904516107704100881868128927947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH1)) = N3.frac (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P04AtanDown ^ 2)) * q11EdgeS005G033082P04AtanH1)) = q11EdgeS005G033082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P04AtanDown ^ 2) 0 5 q11EdgeS005G033082P04AtanH1 q11EdgeS005G033082P04AtanH0 q11EdgeS005G033082P04AtanH1_exact hBridge33
theorem q11EdgeS005G033082P04AtanP0_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31296a5b207f24db : q11EdgeS005G033082P04AtanP1 = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanP1_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP1 = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_31296a5b207f24db
  have hBridge2 : q11EdgeS005G033082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge10 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (252366910234857942001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P04AtanP0 * (q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252366910234857942001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (252366910234857942001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P04AtanP0 * (q11EdgeS005G033082P04AtanDown ^ 2)) = q11EdgeS005G033082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04AtanDown ^ 2) 0 q11EdgeS005G033082P04AtanP0 q11EdgeS005G033082P04AtanP1 q11EdgeS005G033082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_37cfd381b7c911c6 : q11EdgeS005G033082P04AtanP2 = N3.frac (63689057381488846278661426740945079884001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanP2_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP2 = N3.frac (63689057381488846278661426740945079884001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_37cfd381b7c911c6
  have hBridge2 : q11EdgeS005G033082P04AtanP1 = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_31296a5b207f24db
  have hBridge3 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge10 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252366910234857942001 : Int) * (252366910234857942001 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (63689057381488846278661426740945079884001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P04AtanP1 * (q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (63689057381488846278661426740945079884001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63689057381488846278661426740945079884001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (63689057381488846278661426740945079884001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P04AtanP1 * (q11EdgeS005G033082P04AtanDown ^ 2)) = q11EdgeS005G033082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04AtanDown ^ 2) 1 q11EdgeS005G033082P04AtanP1 q11EdgeS005G033082P04AtanP2 q11EdgeS005G033082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0d07f452fe52473 : q11EdgeS005G033082P04AtanP3 = N3.frac (16073010627136912279410851593145950335469280830233018665826001) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanP3_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP3 = N3.frac (16073010627136912279410851593145950335469280830233018665826001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0d07f452fe52473
  have hBridge2 : q11EdgeS005G033082P04AtanP2 = N3.frac (63689057381488846278661426740945079884001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_37cfd381b7c911c6
  have hBridge3 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge10 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63689057381488846278661426740945079884001 : Int) * (252366910234857942001 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16073010627136912279410851593145950335469280830233018665826001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P04AtanP2 * (q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (16073010627136912279410851593145950335469280830233018665826001) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16073010627136912279410851593145950335469280830233018665826001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16073010627136912279410851593145950335469280830233018665826001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P04AtanP2 * (q11EdgeS005G033082P04AtanDown ^ 2)) = q11EdgeS005G033082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04AtanDown ^ 2) 2 q11EdgeS005G033082P04AtanP2 q11EdgeS005G033082P04AtanP3 q11EdgeS005G033082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d5ff455bab7dc9b : q11EdgeS005G033082P04AtanP4 = N3.frac (4056296030142578896545550817834919155088935856063812351010877895160623343615768001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanP4_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP4 = N3.frac (4056296030142578896545550817834919155088935856063812351010877895160623343615768001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0d5ff455bab7dc9b
  have hBridge2 : q11EdgeS005G033082P04AtanP3 = N3.frac (16073010627136912279410851593145950335469280830233018665826001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0d07f452fe52473
  have hBridge3 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge10 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16073010627136912279410851593145950335469280830233018665826001 : Int) * (252366910234857942001 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4056296030142578896545550817834919155088935856063812351010877895160623343615768001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P04AtanP3 * (q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (4056296030142578896545550817834919155088935856063812351010877895160623343615768001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4056296030142578896545550817834919155088935856063812351010877895160623343615768001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4056296030142578896545550817834919155088935856063812351010877895160623343615768001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P04AtanP3 * (q11EdgeS005G033082P04AtanDown ^ 2)) = q11EdgeS005G033082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04AtanDown ^ 2) 3 q11EdgeS005G033082P04AtanP3 q11EdgeS005G033082P04AtanP4 q11EdgeS005G033082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d563d50019d7d34d : q11EdgeS005G033082P04AtanP5 = N3.frac (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanP5_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP5 = N3.frac (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d563d50019d7d34d
  have hBridge2 : q11EdgeS005G033082P04AtanP4 = N3.frac (4056296030142578896545550817834919155088935856063812351010877895160623343615768001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0d5ff455bab7dc9b
  have hBridge3 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge10 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4056296030142578896545550817834919155088935856063812351010877895160623343615768001 : Int) * (252366910234857942001 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P04AtanP4 * (q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P04AtanP4 * (q11EdgeS005G033082P04AtanDown ^ 2)) = q11EdgeS005G033082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04AtanDown ^ 2) 4 q11EdgeS005G033082P04AtanP4 q11EdgeS005G033082P04AtanP5 q11EdgeS005G033082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0758828a2ba20544 : q11EdgeS005G033082P04AtanP6 = N3.frac (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanP6_exact : (q11EdgeS005G033082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P04AtanP6 = N3.frac (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0758828a2ba20544
  have hBridge2 : q11EdgeS005G033082P04AtanP5 = N3.frac (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d563d50019d7d34d
  have hBridge3 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15886060249 : Int) * (-15886060249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (252366910234857942001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P04AtanDown ^ 2) = (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanDown) := pow_two q11EdgeS005G033082P04AtanDown
  have hBridge10 : (q11EdgeS005G033082P04AtanDown ^ 2) = N3.frac (252366910234857942001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1023674896125002833338522676390432990499277076501430307124694756077650681323906233503165644807929710001 : Int) * (252366910234857942001 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P04AtanP5 * (q11EdgeS005G033082P04AtanDown ^ 2)) = N3.frac (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P04AtanP5 * (q11EdgeS005G033082P04AtanDown ^ 2)) = q11EdgeS005G033082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P04AtanDown ^ 2) 5 q11EdgeS005G033082P04AtanP5 q11EdgeS005G033082P04AtanP6 q11EdgeS005G033082P04AtanP5_exact hBridge19
def q11EdgeS005G033082P04AtanSeries : QI := ⟨((-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961 : Rat) / (45045 * 2 ^ 494)), ((-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G033082P04AtanShifted : QI := ⟨((89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G033082P04AtanPositive : QI := ⟨((51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259 : Rat) / (859165191650390625 * 2 ^ 494)), ((255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G033082P04AtanValue : QI := ⟨((-640398262193 : Rat) / 549755813888), ((-40024891387 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_52f7b291589e054c : q11EdgeS005G033082P04AtanSeries.lo = N3.frac (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_782d298de32482ad : q11EdgeS005G033082P04AtanSeries.hi = N3.frac (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanSeries_exact : atser q11EdgeS005G033082P04AtanRatio = q11EdgeS005G033082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P04AtanRatio q11EdgeS005G033082P04AtanDown q11EdgeS005G033082P04AtanUp q11EdgeS005G033082P04AtanH0 q11EdgeS005G033082P04AtanP6 q11EdgeS005G033082P04AtanSeries
    q11EdgeS005G033082P04AtanDown_exact q11EdgeS005G033082P04AtanUp_exact q11EdgeS005G033082P04AtanH0_exact q11EdgeS005G033082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P04AtanDown = N3.frac (-15886060249) (274877906944) := by simp only [q11EdgeS005G033082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P04AtanUp = N3.frac (-63544240995) (1099511627776) := by simp only [q11EdgeS005G033082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P04AtanH0 = N3.frac (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cc4193e075633494
  have hBridge7 : q11EdgeS005G033082P04AtanP6 = N3.frac (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0758828a2ba20544
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-15886060249 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-15886060249 : Int) * (8523515753107920707995755565468352452579623873369916305486846927279058831284946836035744131307406839361303506021891893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-135405084787173037366335308949307310964446820322113237093051539563795650229808191524025755587497632190048332175838708925162661357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanH0) = N3.frac (-135405084787173037366335308949307310964446820322113237093051539563795650229808191524025755587497632190048332175838708925162661357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G033082P04AtanDown) = N3.frac (15886060249) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15886060249) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15886060249 : Int) * (258341670620056118172893566883762955305089516344455776854811959348755600602822651245640493081183604468344989526299607652001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) = N3.frac (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) / (13 : Rat)) = N3.frac (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-135405084787173037366335308949307310964446820322113237093051539563795650229808191524025755587497632190048332175838708925162661357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanH0) - (((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) / (13 : Rat))) = N3.frac (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-135405084787173037366335308949307310964446820322113237093051539563795650229808191524025755587497632190048332175838708925162661357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4104031344297524681055651002179969487810946232986294708231642511780070274352621357150159771681750388815114116932069537184749311408249 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-133001946273886221109873146695500885544531658938584623155304400831906656632453555586759588128737145288803505500125122189510938203163827980568252010275391 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanH0) + (((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) / (13 : Rat))) = N3.frac (-133001946273886221109873146695500885544531658938584623155304400831906656632453555586759588128737145288803505500125122189510938203163827980568252010275391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-63544240995 : Int) * 274877906944 - (-15886060249 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G033082P04AtanUp - q11EdgeS005G033082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-133001946273886221109873146695500885544531658938584623155304400831906656632453555586759588128737145288803505500125122189510938203163827980568252010275391 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanH0) + (((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P04AtanUp - q11EdgeS005G033082P04AtanDown)) = N3.frac (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G033082P04AtanSeries.lo = N3.frac (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52f7b291589e054c
  have hBridge53 : q11EdgeS005G033082P04AtanSeries.hi = N3.frac (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_782d298de32482ad
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanH0) - (((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) / (13 : Rat))) = q11EdgeS005G033082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G033082P04AtanDown * q11EdgeS005G033082P04AtanH0) + (((-q11EdgeS005G033082P04AtanDown) * q11EdgeS005G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P04AtanUp - q11EdgeS005G033082P04AtanDown)) = q11EdgeS005G033082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_66b447b2dce524b0 : q11EdgeS005G033082P04AtanShifted.lo = N3.frac (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93f28d53298c3089 : q11EdgeS005G033082P04AtanShifted.hi = N3.frac (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanShifted_exact : atanS q11EdgeS005G033082P04AtanReduced = q11EdgeS005G033082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P04AtanReduced q11EdgeS005G033082P04AtanRatio q11EdgeS005G033082P04AtanIndex q11EdgeS005G033082P04AtanSeries q11EdgeS005G033082P04AtanShifted
    q11EdgeS005G033082P04AtanIndex_exact q11EdgeS005G033082P04AtanRatio_exact q11EdgeS005G033082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P04AtanSeries.lo = N3.frac (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52f7b291589e054c
  have hBridge9 : q11EdgeS005G033082P04AtanSeries.hi = N3.frac (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_782d298de32482ad
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-133001946273886249550810362677346925260193104045773173685161795426928984677736162222646589392403150339410723254655316678251768542405720670880980069440961 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G033082P04AtanSeries.lo) = N3.frac (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-133001946271790832288375827502874050925247488426587197549406145342282354167039674195843235523538535632521810792241311131222665564122799748225151390786111 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G033082P04AtanSeries.hi) = N3.frac (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P04AtanShifted.lo = N3.frac (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66b447b2dce524b0
  have hBridge21 : q11EdgeS005G033082P04AtanShifted.hi = N3.frac (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93f28d53298c3089
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G033082P04AtanSeries.lo) = q11EdgeS005G033082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G033082P04AtanSeries.hi) = q11EdgeS005G033082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_684d9b6dedacc154 : q11EdgeS005G033082P04AtanPositive.lo = N3.frac (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1e75214ac188af2 : q11EdgeS005G033082P04AtanPositive.hi = N3.frac (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P04AtanPositive_exact : atanP q11EdgeS005G033082P04AtanMagnitude = q11EdgeS005G033082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P04AtanMagnitude q11EdgeS005G033082P04AtanReduced q11EdgeS005G033082P04AtanShifted q11EdgeS005G033082P04AtanPositive
    q11EdgeS005G033082P04AtanReduced_exact q11EdgeS005G033082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P04AtanMagnitude = N3.frac (165573954544551647532941) (71161609977950000000000) := by simp only [q11EdgeS005G033082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (165573954544551647532941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P04AtanShifted.lo = N3.frac (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66b447b2dce524b0
  have hBridge24 : q11EdgeS005G033082P04AtanShifted.hi = N3.frac (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93f28d53298c3089
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (17837482606425644314325366058070883022641793976490098961395685816380558887588850567435141261874974346497945596779232220244831317053097703615816557175314788914252818429 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P04AtanShifted.hi) = N3.frac (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (89187413031928387008873301738449638915579900301535667107764268272413612493027333824224891057210293433912646871476620356548871542001110085971241969565006209599491684367 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P04AtanShifted.lo) = N3.frac (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P04AtanPositive.lo = N3.frac (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_684d9b6dedacc154
  have hBridge46 : q11EdgeS005G033082P04AtanPositive.hi = N3.frac (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1e75214ac188af2
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P04AtanShifted.hi) = q11EdgeS005G033082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P04AtanShifted.lo) = q11EdgeS005G033082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P04AtanValue_exact : atanI q11EdgeS005G033082P04AtanArgument = q11EdgeS005G033082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P04AtanArgument q11EdgeS005G033082P04AtanMagnitude q11EdgeS005G033082P04AtanPositive q11EdgeS005G033082P04AtanValue
    q11EdgeS005G033082P04AtanMagnitude_exact q11EdgeS005G033082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P04AtanArgument = N3.frac (-165573954544551647532941) (71161609977950000000000) := by simp only [q11EdgeS005G033082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-165573954544551647532941 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P04AtanPositive.lo = N3.frac (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_684d9b6dedacc154
  have hBridge10 : q11EdgeS005G033082P04AtanPositive.hi = N3.frac (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1e75214ac188af2
  have hBridge11 : (-q11EdgeS005G033082P04AtanPositive.hi) = N3.frac (-255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1280796524386 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27655182773792047811111551812046807379789680802728921943959894968945625411508133500080635595914808254330847240430844696867883529089110428644228638953806570097802739712 rfl
  have hInt14 : (-255943939190938877292407279733347280671627012914559395383437812680031389122643571921498224165384021888561524001871247233486031459828798212080247437842778966268311881713 : Int) * 1099511627776 < ((-1280796524386 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192062260115245249161676021963005030499031574410307992884869363228436983924642401434793096298608622747066659185137532378640638446650797089514897889046193429902197260287 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P04AtanPositive.hi)) = N3.frac (-1280796524386) 1099511627776 := root129_rdn_cert (-1280796524386 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P04AtanPositive.lo) = N3.frac (-51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1280796524384 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (-51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5531633294340313207873026628347409671472289998368588312715124697781971910513084593651228671712646259596752924747060040356640895704529785687564250944571099369508438015 rfl
  have hInt19 : (-51188787838147808545711032793399463597826801092953861698965909118895404520716501323512099173307738183062014845995817866760751776887315578918972802330502338741148768259 : Int) * 1099511627776 ≤ (-1280796524384 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38411855283467146186684488126662957904291961044238794653050726941694549956717022393323517707192039940682748360366615374745063499443451717944261054655428900630491561984 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P04AtanPositive.lo)) = N3.frac (-1280796524384) 1099511627776 := root129_rup_cert (-1280796524384 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P04AtanValue.lo = N3.frac (-640398262193) (549755813888) := by simp only [q11EdgeS005G033082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P04AtanValue.hi = N3.frac (-40024891387) (34359738368) := by simp only [q11EdgeS005G033082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1280796524386 : Int) * 549755813888 = (-640398262193 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P04AtanPositive.hi)) = q11EdgeS005G033082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1280796524384 : Int) * 34359738368 = (-40024891387 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P04AtanPositive.lo)) = q11EdgeS005G033082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P04 : EV := ⟨⟨((136472235779 : Rat) / 274877906944), ((272944471559 : Rat) / 549755813888)⟩, ⟨((-208368883021 : Rat) / 2199023255552), ((-208368883019 : Rat) / 2199023255552)⟩, ⟨((-640398262193 : Rat) / 549755813888), ((-40024891387 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G033082P04AtU_exact : edge q11EdgeS005G033082P04U q11EdgeS005G033082Y = q11EdgeS005G033082P04 := by
  refine q11Edge082_exact q11EdgeS005G033082P04U q11EdgeS005G033082Y q11EdgeS005G033082P04LogArgument q11EdgeS005G033082P04AtanArgument q11EdgeS005G033082P04LogValue q11EdgeS005G033082P04AtanValue q11EdgeS005G033082P04
    q11EdgeS005G033082P04LogArgument_exact q11EdgeS005G033082P04AtanArgument_exact q11EdgeS005G033082P04LogValue_exact q11EdgeS005G033082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P04U = N3.frac (-165573954544551647532941) (198130364968397742205000) := by simp only [q11EdgeS005G033082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (198130364968397742205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-165573954544551647532941 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P04LogValue.lo = N3.frac (-208368883021) (1099511627776) := by simp only [q11EdgeS005G033082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P04LogValue.hi = N3.frac (-208368883019) (1099511627776) := by simp only [q11EdgeS005G033082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-208368883021 : Int) * (2199023255552 : Int) = (-208368883021 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) = N3.frac (-208368883021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-208368883019 : Int) * (2199023255552 : Int) = (-208368883019 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) = N3.frac (-208368883019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P04AtanValue.lo = N3.frac (-640398262193) (549755813888) := by simp only [q11EdgeS005G033082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P04AtanValue.hi = N3.frac (-40024891387) (34359738368) := by simp only [q11EdgeS005G033082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-208368883019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2407392138571 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2407392138571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-165573954544551647532941 : Int) * (-2407392138571 : Int) * (435693280196511936660845530972160000 : Int) = (398601436522665735050688250159167311 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) - (1 : Rat))) = N3.frac (398601436522665735050688250159167311) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-640398262193 : Int) * (170192687576762475258142785536 : Int) = (-71205892757398795388506796875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.lo) = N3.frac (-71205892757398795388506796875) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((398601436522665735050688250159167311 : Int) * 170192687576762475258142785536 + (-71205892757398795388506796875 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (216314351063724818856110850159167311 : Int) * 435693280196511936660845530972160000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.lo)) = N3.frac (216314351063724818856110850159167311) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-208368883021 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2407392138573 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2407392138573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-165573954544551647532941 : Int) * (-2407392138573 : Int) * (435693280196511936660845530972160000 : Int) = (398601436522996882959777353454233193 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) - (1 : Rat))) = N3.frac (398601436522996882959777353454233193) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (818234074888281131048763392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-40024891387 : Int) * (818234074888281131048763392 : Int) = (-342336022871575025831328125 : Int) * 39626072993679548441 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.hi) = N3.frac (-342336022871575025831328125) (818234074888281131048763392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (818234074888281131048763392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((398601436522996882959777353454233193 : Int) * 818234074888281131048763392 + (-342336022871575025831328125 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (216314351064340613205111753454233193 : Int) * 435693280196511936660845530972160000 * 818234074888281131048763392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.hi)) = N3.frac (216314351064340613205111753454233193) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt79 : (545888943116 : Int) * 435693280196511936660845530972160000 ≤ (216314351063724818856110850159167311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (216314351063724818856110850159167311 : Int) * 1099511627776 < ((545888943116 : Int)+1) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.lo))) = N3.frac (545888943116) 1099511627776 := root129_rdn_cert (545888943116 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt83 : ((545888943118 : Int)-1) * 435693280196511936660845530972160000 < (216314351064340613205111753454233193 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (216314351064340613205111753454233193 : Int) * 1099511627776 ≤ (545888943118 : Int) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.hi))) = N3.frac (545888943118) 1099511627776 := root129_rup_cert (545888943118 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P04.g.lo = N3.frac (136472235779) (274877906944) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (545888943116 : Int) * 274877906944 = (136472235779 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.lo))) = q11EdgeS005G033082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P04.g.hi = N3.frac (272944471559) (549755813888) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (545888943118 : Int) * 549755813888 = (272944471559 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P04AtanValue.hi))) = q11EdgeS005G033082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P04.l.lo = N3.frac (-208368883021) (2199023255552) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-208368883021 : Int) * 2199023255552 = (-208368883021 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.lo) = q11EdgeS005G033082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P04.l.hi = N3.frac (-208368883019) (2199023255552) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-208368883019 : Int) * 2199023255552 = (-208368883019 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P04LogValue.hi) = q11EdgeS005G033082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P04.a.lo = N3.frac (-640398262193) (549755813888) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-640398262193 : Int) * 549755813888 = (-640398262193 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P04AtanValue.lo = q11EdgeS005G033082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P04.a.hi = N3.frac (-40024891387) (34359738368) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-40024891387 : Int) * 34359738368 = (-40024891387 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P04AtanValue.hi = q11EdgeS005G033082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P04_exact : edge (q11EdgeS005G033082X - pinnedEdge 4) q11EdgeS005G033082Y = q11EdgeS005G033082P04 := by
  rw [q11EdgeS005G033082P04U_exact]
  exact q11EdgeS005G033082P04AtU_exact

end Li2Lean.P0.Q11Data
end
