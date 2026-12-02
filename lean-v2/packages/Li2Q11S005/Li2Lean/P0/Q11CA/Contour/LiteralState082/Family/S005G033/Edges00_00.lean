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

def q11EdgeS005G033082P00U : Rat := ((-66508772060352776430441 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082P00LogArgument : Rat := ((9487391495629835097487008779766794693711454481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082P00AtanArgument : Rat := ((-66508772060352776430441 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082P00U_exact : q11EdgeS005G033082X - pinnedEdge 0 = q11EdgeS005G033082P00U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (8 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (-66508772060352776430441 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 0) = N3.frac (-66508772060352776430441) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P00U = N3.frac (-66508772060352776430441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-66508772060352776430441 : Int) * 198130364968397742205000 = (-66508772060352776430441 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 0) = q11EdgeS005G033082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P00LogArgument_exact : q11EdgeS005G033082P00U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P00LogArgument := by
  have hBridge1 : q11EdgeS005G033082P00U = N3.frac (-66508772060352776430441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66508772060352776430441 : Int) * (-66508772060352776430441 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (4423416760975962098000806279766794693711454481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00U * q11EdgeS005G033082P00U) = N3.frac (4423416760975962098000806279766794693711454481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00U ^ 2) = (q11EdgeS005G033082P00U * q11EdgeS005G033082P00U) := pow_two q11EdgeS005G033082P00U
  have hBridge8 : (q11EdgeS005G033082P00U ^ 2) = N3.frac (4423416760975962098000806279766794693711454481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4423416760975962098000806279766794693711454481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (9487391495629835097487008779766794693711454481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P00U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (9487391495629835097487008779766794693711454481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P00LogArgument = N3.frac (9487391495629835097487008779766794693711454481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9487391495629835097487008779766794693711454481 : Int) * 39255641522510491257503812347741638262025000000 = (9487391495629835097487008779766794693711454481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P00U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P00AtanArgument_exact : q11EdgeS005G033082P00U / q11EdgeS005G033082Y = q11EdgeS005G033082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P00U = N3.frac (-66508772060352776430441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66508772060352776430441 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-66508772060352776430441 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00U / q11EdgeS005G033082Y) = N3.frac (-66508772060352776430441) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P00AtanArgument = N3.frac (-66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-66508772060352776430441 : Int) * 71161609977950000000000 = (-66508772060352776430441 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P00U / q11EdgeS005G033082Y) = q11EdgeS005G033082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P00LogK : Int := -2
def q11EdgeS005G033082P00LogDown : Rat := ((1062929745853 : Rat) / 1099511627776)
def q11EdgeS005G033082P00LogUp : Rat := ((531464872927 : Rat) / 549755813888)
def q11EdgeS005G033082P00LogY : Rat := ((-36581881923 : Rat) / 2162441373629)
theorem q11EdgeS005G033082P00LogK_exact : logRed q11EdgeS005G033082P00LogArgument = q11EdgeS005G033082P00LogK := by
  have hBridge1 : q11EdgeS005G033082P00LogArgument = N3.frac (9487391495629835097487008779766794693711454481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12153343373065719555294948599415406395251416079 : Int) * 9487391495629835097487008779766794693711454481 + (2937247286991196988035115565785811477546511920 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P00LogArgument.num = (9487391495629835097487008779766794693711454481 : Int) ∧ q11EdgeS005G033082P00LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-12153343373065719555294948599415406395251416079) (2937247286991196988035115565785811477546511920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 9487391495629835097487008779766794693711454481 := by decide +kernel
  have hInt6 : (9487391495629835097487008779766794693711454481 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9487391495629835097487008779766794693711454481 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9487391495629835097487008779766794693711454481 : Int) * 4 * (9813910380627622814375953086935409565506250000 : Int) = (9487391495629835097487008779766794693711454481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P00LogArgument / pow2z (-2 : Int)) = N3.frac (9487391495629835097487008779766794693711454481) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (9813910380627622814375953086935409565506250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (9487391495629835097487008779766794693711454481 : Int) * 3 ≤ (4 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (9813910380627622814375953086935409565506250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 9813910380627622814375953086935409565506250000 ≤ (9487391495629835097487008779766794693711454481 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (152 : Int) - 154 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9487391495629835097487008779766794693711454481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G033082P00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G033082P00LogDown_exact : rdn (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK) = q11EdgeS005G033082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G033082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G033082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G033082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082P00LogArgument = N3.frac (9487391495629835097487008779766794693711454481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9487391495629835097487008779766794693711454481 : Int) * 4 * (9813910380627622814375953086935409565506250000 : Int) = (9487391495629835097487008779766794693711454481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK) = N3.frac (9487391495629835097487008779766794693711454481) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (9813910380627622814375953086935409565506250000 : Nat) := by decide +kernel
  have hInt18 : (1062929745853 : Int) * 9813910380627622814375953086935409565506250000 ≤ (9487391495629835097487008779766794693711454481 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (9487391495629835097487008779766794693711454481 : Int) * 1099511627776 < ((1062929745853 : Int)+1) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK)) = N3.frac (1062929745853) 1099511627776 := root129_rdn_cert (1062929745853 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P00LogDown = N3.frac (1062929745853) (1099511627776) := by simp only [q11EdgeS005G033082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1062929745853 : Int) * 1099511627776 = (1062929745853 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK)) = q11EdgeS005G033082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G033082P00LogUp_exact : rup (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK) = q11EdgeS005G033082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G033082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G033082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G033082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G033082P00LogArgument = N3.frac (9487391495629835097487008779766794693711454481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9487391495629835097487008779766794693711454481 : Int) * 4 * (9813910380627622814375953086935409565506250000 : Int) = (9487391495629835097487008779766794693711454481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK) = N3.frac (9487391495629835097487008779766794693711454481) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (9813910380627622814375953086935409565506250000 : Nat) := by decide +kernel
  have hInt25 : ((1062929745854 : Int)-1) * 9813910380627622814375953086935409565506250000 < (9487391495629835097487008779766794693711454481 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (9487391495629835097487008779766794693711454481 : Int) * 1099511627776 ≤ (1062929745854 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK)) = N3.frac (1062929745854) 1099511627776 := root129_rup_cert (1062929745854 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G033082P00LogUp = N3.frac (531464872927) (549755813888) := by simp only [q11EdgeS005G033082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1062929745854 : Int) * 549755813888 = (531464872927 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G033082P00LogArgument / pow2z q11EdgeS005G033082P00LogK)) = q11EdgeS005G033082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G033082P00LogY_exact : logCoordinate q11EdgeS005G033082P00LogDown = q11EdgeS005G033082P00LogY := by
  have hBridge1 : q11EdgeS005G033082P00LogDown = N3.frac (1062929745853) (1099511627776) := by simp only [q11EdgeS005G033082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1062929745853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-36581881923 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P00LogDown - (1 : Rat)) = N3.frac (-36581881923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1062929745853 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2162441373629 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P00LogDown + (1 : Rat)) = N3.frac (2162441373629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-36581881923 : Int) * 1099511627776 * (2162441373629 : Int) = (-36581881923 : Int) * 1099511627776 * (2162441373629 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P00LogDown - (1 : Rat)) / (q11EdgeS005G033082P00LogDown + (1 : Rat))) = N3.frac (-36581881923) (2162441373629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P00LogDown = ((q11EdgeS005G033082P00LogDown - (1 : Rat)) / (q11EdgeS005G033082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P00LogDown = N3.frac (-36581881923) (2162441373629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-36581881923 : Int) * 2162441373629 = (-36581881923 : Int) * 2162441373629 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P00LogDown = q11EdgeS005G033082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P00LogH0 : Rat := ((860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212 : Rat) / 860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385)
def q11EdgeS005G033082P00LogH1 : Rat := ((184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289 : Rat) / 552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955)
def q11EdgeS005G033082P00LogH2 : Rat := ((7874909382683827931281970851349986785480846314587708926985115411073078461792 : Rat) / 39366497970838107602635738977787905590795597073650038928344684857582626362585)
def q11EdgeS005G033082P00LogH3 : Rat := ((240583995612748283052409360963256507150556653147495 : Rat) / 1683713109630898000584344567728379418393122943743837)
def q11EdgeS005G033082P00LogH4 : Rat := ((51449723744972494970527412 : Rat) / 462939116743865161286334459)
def q11EdgeS005G033082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P00LogP1 : Rat := ((1338234085028314177929 : Rat) / 4676152694382476376629641)
def q11EdgeS005G033082P00LogP2 : Rat := ((1790870466331569220987486712601795070729041 : Rat) / 21866404021180493514082396983485446992118479788881)
def q11EdgeS005G033082P00LogP3 : Rat := ((2396603899915457868093855332121140815697718977719902206621536089 : Rat) / 102250644080098980786066854487760793742326226165324776437258921708006821721)
def q11EdgeS005G033082P00LogP4 : Rat := ((3207217027178652206712172766638218420596653962774258127182253587160155459787240779681 : Rat) / 478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161)
def q11EdgeS005G033082P00LogP5 : Rat := ((4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649 : Rat) / 2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201)
def q11EdgeS005G033082P00LogP6 : Rat := ((5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921 : Rat) / 10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841)
theorem q11EdgeS005G033082P00LogH6_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 6 0 = q11EdgeS005G033082P00LogH6 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P00LogH5_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 5 1 = q11EdgeS005G033082P00LogH5 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1338234085028314177929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4676152694382476376629641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH6)) = q11EdgeS005G033082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 5 0 q11EdgeS005G033082P00LogH6 q11EdgeS005G033082P00LogH5 q11EdgeS005G033082P00LogH6_exact hBridge32
theorem q11EdgeS005G033082P00LogH4_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 4 2 = q11EdgeS005G033082P00LogH4 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH4 = N3.frac (51449723744972494970527412) (462939116743865161286334459) := by simp only [q11EdgeS005G033082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51437679638207240142926051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1338234085028314177929 : Int) * (1 : Int) * (51437679638207240142926051 : Int) = (1338234085028314177929 : Int) * 4676152694382476376629641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH5) = N3.frac (1338234085028314177929) (51437679638207240142926051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51437679638207240142926051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (462939116743865161286334459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51437679638207240142926051 + (1338234085028314177929 : Int) * 9) * (462939116743865161286334459 : Int) = (51449723744972494970527412 : Int) * 9 * 51437679638207240142926051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH5)) = N3.frac (51449723744972494970527412) (462939116743865161286334459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462939116743865161286334459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (462939116743865161286334459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51449723744972494970527412 : Int) * 462939116743865161286334459 = (51449723744972494970527412 : Int) * 462939116743865161286334459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH5)) = q11EdgeS005G033082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 4 1 q11EdgeS005G033082P00LogH5 q11EdgeS005G033082P00LogH4 q11EdgeS005G033082P00LogH5_exact hBridge32
theorem q11EdgeS005G033082P00LogH3_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 3 3 = q11EdgeS005G033082P00LogH3 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH3 = N3.frac (240583995612748283052409360963256507150556653147495) (1683713109630898000584344567728379418393122943743837) := by simp only [q11EdgeS005G033082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P00LogH4 = N3.frac (51449723744972494970527412) (462939116743865161286334459) := by simp only [q11EdgeS005G033082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (462939116743865161286334459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (240530444232985428654906366818339916913303277677691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1338234085028314177929 : Int) * (51449723744972494970527412 : Int) * (240530444232985428654906366818339916913303277677691 : Int) = (7650197108979199643284877845227176750482209972 : Int) * 4676152694382476376629641 * 462939116743865161286334459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH4) = N3.frac (7650197108979199643284877845227176750482209972) (240530444232985428654906366818339916913303277677691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (240530444232985428654906366818339916913303277677691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1683713109630898000584344567728379418393122943743837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 240530444232985428654906366818339916913303277677691 + (7650197108979199643284877845227176750482209972 : Int) * 7) * (1683713109630898000584344567728379418393122943743837 : Int) = (240583995612748283052409360963256507150556653147495 : Int) * 7 * 240530444232985428654906366818339916913303277677691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH4)) = N3.frac (240583995612748283052409360963256507150556653147495) (1683713109630898000584344567728379418393122943743837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1683713109630898000584344567728379418393122943743837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1683713109630898000584344567728379418393122943743837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (240583995612748283052409360963256507150556653147495 : Int) * 1683713109630898000584344567728379418393122943743837 = (240583995612748283052409360963256507150556653147495 : Int) * 1683713109630898000584344567728379418393122943743837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH4)) = q11EdgeS005G033082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 3 2 q11EdgeS005G033082P00LogH4 q11EdgeS005G033082P00LogH3 q11EdgeS005G033082P00LogH4_exact hBridge32
theorem q11EdgeS005G033082P00LogH2_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 2 4 = q11EdgeS005G033082P00LogH2 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH2 = N3.frac (7874909382683827931281970851349986785480846314587708926985115411073078461792) (39366497970838107602635738977787905590795597073650038928344684857582626362585) := by simp only [q11EdgeS005G033082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P00LogH3 = N3.frac (240583995612748283052409360963256507150556653147495) (1683713109630898000584344567728379418393122943743837) := by simp only [q11EdgeS005G033082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1683713109630898000584344567728379418393122943743837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7873299594167621520527147795557581118159119414730007785668936971516525272517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1338234085028314177929 : Int) * (240583995612748283052409360963256507150556653147495 : Int) * (7873299594167621520527147795557581118159119414730007785668936971516525272517 : Int) = (321957703241282150964611158481133464345379971540228263235687911310637855 : Int) * 4676152694382476376629641 * 1683713109630898000584344567728379418393122943743837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH3) = N3.frac (321957703241282150964611158481133464345379971540228263235687911310637855) (7873299594167621520527147795557581118159119414730007785668936971516525272517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7873299594167621520527147795557581118159119414730007785668936971516525272517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39366497970838107602635738977787905590795597073650038928344684857582626362585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7873299594167621520527147795557581118159119414730007785668936971516525272517 + (321957703241282150964611158481133464345379971540228263235687911310637855 : Int) * 5) * (39366497970838107602635738977787905590795597073650038928344684857582626362585 : Int) = (7874909382683827931281970851349986785480846314587708926985115411073078461792 : Int) * 5 * 7873299594167621520527147795557581118159119414730007785668936971516525272517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH3)) = N3.frac (7874909382683827931281970851349986785480846314587708926985115411073078461792) (39366497970838107602635738977787905590795597073650038928344684857582626362585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39366497970838107602635738977787905590795597073650038928344684857582626362585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39366497970838107602635738977787905590795597073650038928344684857582626362585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7874909382683827931281970851349986785480846314587708926985115411073078461792 : Int) * 39366497970838107602635738977787905590795597073650038928344684857582626362585 = (7874909382683827931281970851349986785480846314587708926985115411073078461792 : Int) * 39366497970838107602635738977787905590795597073650038928344684857582626362585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH3)) = q11EdgeS005G033082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 2 3 q11EdgeS005G033082P00LogH3 q11EdgeS005G033082P00LogH2 q11EdgeS005G033082P00LogH3_exact hBridge32
theorem q11EdgeS005G033082P00LogH1_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 1 5 = q11EdgeS005G033082P00LogH1 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH1 = N3.frac (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289) (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955) := by simp only [q11EdgeS005G033082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P00LogH2 = N3.frac (7874909382683827931281970851349986785480846314587708926985115411073078461792) (39366497970838107602635738977787905590795597073650038928344684857582626362585) := by simp only [q11EdgeS005G033082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39366497970838107602635738977787905590795597073650038928344684857582626362585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (184083755554736905808411266549074363290353924811998139537563873575988287497069423324126755237524381985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1338234085028314177929 : Int) * (7874909382683827931281970851349986785480846314587708926985115411073078461792 : Int) * (184083755554736905808411266549074363290353924811998139537563873575988287497069423324126755237524381985 : Int) = (10538472152416778901352632594850158288384966788523808244522998029591898250733147700708956316188768 : Int) * 4676152694382476376629641 * 39366497970838107602635738977787905590795597073650038928344684857582626362585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH2) = N3.frac (10538472152416778901352632594850158288384966788523808244522998029591898250733147700708956316188768) (184083755554736905808411266549074363290353924811998139537563873575988287497069423324126755237524381985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (184083755554736905808411266549074363290353924811998139537563873575988287497069423324126755237524381985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 184083755554736905808411266549074363290353924811998139537563873575988287497069423324126755237524381985 + (10538472152416778901352632594850158288384966788523808244522998029591898250733147700708956316188768 : Int) * 3) * (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 : Int) = (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289 : Int) * 3 * 184083755554736905808411266549074363290353924811998139537563873575988287497069423324126755237524381985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH2)) = N3.frac (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289) (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289 : Int) * 552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 = (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289 : Int) * 552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH2)) = q11EdgeS005G033082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 1 4 q11EdgeS005G033082P00LogH2 q11EdgeS005G033082P00LogH1 q11EdgeS005G033082P00LogH2_exact hBridge32
theorem q11EdgeS005G033082P00LogH0_exact : hsum (q11EdgeS005G033082P00LogY ^ 2) 0 6 = q11EdgeS005G033082P00LogH0 := by
  have hBridge1 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge8 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P00LogH0 = N3.frac (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212) (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385) := by simp only [q11EdgeS005G033082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P00LogH1 = N3.frac (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289) (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955) := by simp only [q11EdgeS005G033082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1338234085028314177929 : Int) * (184115370971194156145115324446858913765219079712363710962297442570077063191821622767228882106472948289 : Int) * (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) = (82129821670428216093115922100439391209101595584308398093825362602985448213181803281857575038663178149670889981826654037827 : Int) * 4676152694382476376629641 * 552251266664210717425233799647223089871061774435994418612691620727964862491208269972380265712573145955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH1) = N3.frac (82129821670428216093115922100439391209101595584308398093825362602985448213181803281857575038663178149670889981826654037827) (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 + (82129821670428216093115922100439391209101595584308398093825362602985448213181803281857575038663178149670889981826654037827 : Int) * 1) * (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) = (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212 : Int) * 1 * 860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH1)) = N3.frac (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212) (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212 : Int) * 860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 = (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212 : Int) * 860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P00LogY ^ 2) * q11EdgeS005G033082P00LogH1)) = q11EdgeS005G033082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 0 5 q11EdgeS005G033082P00LogH1 q11EdgeS005G033082P00LogH0 q11EdgeS005G033082P00LogH1_exact hBridge32
theorem q11EdgeS005G033082P00LogP0_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P00LogP0 := by
  have hBridge1 : q11EdgeS005G033082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P00LogP1_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P00LogP1 := by
  have hBridge1 : q11EdgeS005G033082P00LogP1 = N3.frac (1338234085028314177929) (4676152694382476376629641) := by simp only [q11EdgeS005G033082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge10 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1338234085028314177929 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 1 * 4676152694382476376629641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P00LogP0 * (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1338234085028314177929 : Int) * 4676152694382476376629641 = (1338234085028314177929 : Int) * 4676152694382476376629641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P00LogP0 * (q11EdgeS005G033082P00LogY ^ 2)) = q11EdgeS005G033082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 0 q11EdgeS005G033082P00LogP0 q11EdgeS005G033082P00LogP1 q11EdgeS005G033082P00LogP0_exact hBridge19
theorem q11EdgeS005G033082P00LogP2_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P00LogP2 := by
  have hBridge1 : q11EdgeS005G033082P00LogP2 = N3.frac (1790870466331569220987486712601795070729041) (21866404021180493514082396983485446992118479788881) := by simp only [q11EdgeS005G033082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P00LogP1 = N3.frac (1338234085028314177929) (4676152694382476376629641) := by simp only [q11EdgeS005G033082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge10 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge9.trans hBridge8
  have hInt11 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21866404021180493514082396983485446992118479788881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1338234085028314177929 : Int) * (1338234085028314177929 : Int) * (21866404021180493514082396983485446992118479788881 : Int) = (1790870466331569220987486712601795070729041 : Int) * 4676152694382476376629641 * 4676152694382476376629641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P00LogP1 * (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (1790870466331569220987486712601795070729041) (21866404021180493514082396983485446992118479788881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21866404021180493514082396983485446992118479788881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21866404021180493514082396983485446992118479788881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1790870466331569220987486712601795070729041 : Int) * 21866404021180493514082396983485446992118479788881 = (1790870466331569220987486712601795070729041 : Int) * 21866404021180493514082396983485446992118479788881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P00LogP1 * (q11EdgeS005G033082P00LogY ^ 2)) = q11EdgeS005G033082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 1 q11EdgeS005G033082P00LogP1 q11EdgeS005G033082P00LogP2 q11EdgeS005G033082P00LogP1_exact hBridge19
theorem q11EdgeS005G033082P00LogP3_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P00LogP3 := by
  have hBridge1 : q11EdgeS005G033082P00LogP3 = N3.frac (2396603899915457868093855332121140815697718977719902206621536089) (102250644080098980786066854487760793742326226165324776437258921708006821721) := by simp only [q11EdgeS005G033082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P00LogP2 = N3.frac (1790870466331569220987486712601795070729041) (21866404021180493514082396983485446992118479788881) := by simp only [q11EdgeS005G033082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge10 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge9.trans hBridge8
  have hInt11 : (21866404021180493514082396983485446992118479788881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (102250644080098980786066854487760793742326226165324776437258921708006821721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1790870466331569220987486712601795070729041 : Int) * (1338234085028314177929 : Int) * (102250644080098980786066854487760793742326226165324776437258921708006821721 : Int) = (2396603899915457868093855332121140815697718977719902206621536089 : Int) * 21866404021180493514082396983485446992118479788881 * 4676152694382476376629641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P00LogP2 * (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (2396603899915457868093855332121140815697718977719902206621536089) (102250644080098980786066854487760793742326226165324776437258921708006821721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102250644080098980786066854487760793742326226165324776437258921708006821721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (102250644080098980786066854487760793742326226165324776437258921708006821721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2396603899915457868093855332121140815697718977719902206621536089 : Int) * 102250644080098980786066854487760793742326226165324776437258921708006821721 = (2396603899915457868093855332121140815697718977719902206621536089 : Int) * 102250644080098980786066854487760793742326226165324776437258921708006821721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P00LogP2 * (q11EdgeS005G033082P00LogY ^ 2)) = q11EdgeS005G033082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 2 q11EdgeS005G033082P00LogP2 q11EdgeS005G033082P00LogP3 q11EdgeS005G033082P00LogP2_exact hBridge19
theorem q11EdgeS005G033082P00LogP4_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P00LogP4 := by
  have hBridge1 : q11EdgeS005G033082P00LogP4 = N3.frac (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681) (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161) := by simp only [q11EdgeS005G033082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P00LogP3 = N3.frac (2396603899915457868093855332121140815697718977719902206621536089) (102250644080098980786066854487760793742326226165324776437258921708006821721) := by simp only [q11EdgeS005G033082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge10 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge9.trans hBridge8
  have hInt11 : (102250644080098980786066854487760793742326226165324776437258921708006821721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2396603899915457868093855332121140815697718977719902206621536089 : Int) * (1338234085028314177929 : Int) * (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 : Int) = (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681 : Int) * 102250644080098980786066854487760793742326226165324776437258921708006821721 * 4676152694382476376629641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P00LogP3 * (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681) (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681 : Int) * 478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 = (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681 : Int) * 478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P00LogP3 * (q11EdgeS005G033082P00LogY ^ 2)) = q11EdgeS005G033082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 3 q11EdgeS005G033082P00LogP3 q11EdgeS005G033082P00LogP4 q11EdgeS005G033082P00LogP3_exact hBridge19
theorem q11EdgeS005G033082P00LogP5_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P00LogP5 := by
  have hBridge1 : q11EdgeS005G033082P00LogP5 = N3.frac (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649) (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201) := by simp only [q11EdgeS005G033082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P00LogP4 = N3.frac (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681) (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161) := by simp only [q11EdgeS005G033082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge10 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge9.trans hBridge8
  have hInt11 : (478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3207217027178652206712172766638218420596653962774258127182253587160155459787240779681 : Int) * (1338234085028314177929 : Int) * (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 : Int) = (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649 : Int) * 478139624817498456645224068958634709845075129381813349448217853444125422070310190452277286331232161 * 4676152694382476376629641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P00LogP4 * (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649) (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649 : Int) * 2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 = (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649 : Int) * 2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P00LogP4 * (q11EdgeS005G033082P00LogY ^ 2)) = q11EdgeS005G033082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 4 q11EdgeS005G033082P00LogP4 q11EdgeS005G033082P00LogP5 q11EdgeS005G033082P00LogP4_exact hBridge19
theorem q11EdgeS005G033082P00LogP6_exact : (q11EdgeS005G033082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P00LogP6 := by
  have hBridge1 : q11EdgeS005G033082P00LogP6 = N3.frac (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921) (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841) := by simp only [q11EdgeS005G033082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P00LogP5 = N3.frac (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649) (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201) := by simp only [q11EdgeS005G033082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge10 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge9.trans hBridge8
  have hInt11 : (2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4292007143853653480947150168175271701922091081467172405027590044525251029664183610978806366804852521860649 : Int) * (1338234085028314177929 : Int) * (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 : Int) = (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921 : Int) * 2235853894881371777605659514887534438347784614623704622902697368626114574291701601882404744630629642049238069396811885084201 * 4676152694382476376629641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P00LogP5 * (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921) (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921 : Int) * 10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 = (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921 : Int) * 10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P00LogP5 * (q11EdgeS005G033082P00LogY ^ 2)) = q11EdgeS005G033082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00LogY ^ 2) 5 q11EdgeS005G033082P00LogP5 q11EdgeS005G033082P00LogP6 q11EdgeS005G033082P00LogP5_exact hBridge19
def q11EdgeS005G033082P00LogPositive : QI := ⟨((-1561451054189 : Rat) / 1099511627776), ((-1561451054187 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082P00LogPositive_exact : logPos q11EdgeS005G033082P00LogArgument q11EdgeS005G033082P00LogK = q11EdgeS005G033082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P00LogArgument q11EdgeS005G033082P00LogK q11EdgeS005G033082P00LogDown q11EdgeS005G033082P00LogUp q11EdgeS005G033082P00LogY q11EdgeS005G033082P00LogH0 q11EdgeS005G033082P00LogP6 q11EdgeS005G033082P00LogPositive
    q11EdgeS005G033082P00LogDown_exact q11EdgeS005G033082P00LogUp_exact q11EdgeS005G033082P00LogY_exact q11EdgeS005G033082P00LogH0_exact q11EdgeS005G033082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P00LogDown = N3.frac (1062929745853) (1099511627776) := by simp only [q11EdgeS005G033082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P00LogUp = N3.frac (531464872927) (549755813888) := by simp only [q11EdgeS005G033082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P00LogY = N3.frac (-36581881923) (2162441373629) := by simp only [q11EdgeS005G033082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P00LogH0 = N3.frac (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212) (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385) := by simp only [q11EdgeS005G033082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P00LogP6 = N3.frac (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921) (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841) := by simp only [q11EdgeS005G033082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1062929745853 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2162441373629 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-36581881923 : Int) * 1 < (0 : Int) * 2162441373629 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082P00LogY) = N3.frac (36581881923) (2162441373629) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-36581881923) (2162441373629))
  have hInt18 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-36581881923 : Int) * (860885879350998562594272029153801198155106178225710588215632312283657096550518298528007684257831075367106327607754402411455212 : Int) * (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) = (-31492825587596253288966383926645969037526019651380738380875136510744206388632071001202441813956642287159597554733026608199281027986932676 : Int) * 2162441373629 * 860803749529328134378178913231700758763897076630126279817538486921054111102305116724725826682792412188956656717772575757417385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0) = N3.frac (-31492825587596253288966383926645969037526019651380738380875136510744206388632071001202441813956642287159597554733026608199281027986932676) (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-31492825587596253288966383926645969037526019651380738380875136510744206388632071001202441813956642287159597554733026608199281027986932676 : Int) * (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) = (-62985651175192506577932767853291938075052039302761476761750273021488412777264142002404883627913284574319195109466053216398562055973865352 : Int) * 1 * 1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) = N3.frac (-62985651175192506577932767853291938075052039302761476761750273021488412777264142002404883627913284574319195109466053216398562055973865352) (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22608744539399448480221068585875379929914312388974838100804504675058169380200076936043873536603717822772653313903274501912973127943886925919333997886535653450989 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36581881923 : Int) * (5743710253089981993925985882061878666955299215920022659155751916838828609752713601897521044553045829469878745545731777929415921 : Int) * (22608744539399448480221068585875379929914312388974838100804504675058169380200076936043873536603717822772653313903274501912973127943886925919333997886535653450989 : Int) = (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * 2162441373629 * 10455194214795080744653770919822369686665277216772146326972271000566271037972733262701510620035879068787168168760404920241358346001305685471877401841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) = N3.frac (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083) (22608744539399448480221068585875379929914312388974838100804504675058169380200076936043873536603717822772653313903274501912973127943886925919333997886535653450989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2162441373629 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-36581881923 : Int) * (-36581881923 : Int) * (4676152694382476376629641 : Int) = (1338234085028314177929 : Int) * 2162441373629 * 2162441373629 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) = N3.frac (1338234085028314177929) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082P00LogY ^ 2) = (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogY) := pow_two q11EdgeS005G033082P00LogY
  have hBridge39 : (q11EdgeS005G033082P00LogY ^ 2) = N3.frac (1338234085028314177929) (4676152694382476376629641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4676152694382476376629641 - (1338234085028314177929 : Int) * 1) * (4676152694382476376629641 : Int) = (4674814460297448062451712 : Int) * 1 * 4676152694382476376629641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2)) = N3.frac (4674814460297448062451712) (4676152694382476376629641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22608744539399448480221068585875379929914312388974838100804504675058169380200076936043873536603717822772653313903274501912973127943886925919333997886535653450989 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4676152694382476376629641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22602274307450293185051785799281337422581172234791663434200525127972864506234984743236183193314242266371235118289659719427275967179243871027285553789442822504448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4674814460297448062451712 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * 4676152694382476376629641 * (22602274307450293185051785799281337422581172234791663434200525127972864506234984743236183193314242266371235118289659719427275967179243871027285553789442822504448 : Int) = (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * 22608744539399448480221068585875379929914312388974838100804504675058169380200076936043873536603717822772653313903274501912973127943886925919333997886535653450989 * (4674814460297448062451712 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))) = N3.frac (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083) (22602274307450293185051785799281337422581172234791663434200525127972864506234984743236183193314242266371235118289659719427275967179243871027285553789442822504448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22602274307450293185051785799281337422581172234791663434200525127972864506234984743236183193314242266371235118289659719427275967179243871027285553789442822504448 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * (11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 : Int) = (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * 1 * 22602274307450293185051785799281337422581172234791663434200525127972864506234984743236183193314242266371235118289659719427275967179243871027285553789442822504448 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2)))) = N3.frac (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083) (11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G033082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G033082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G033082P00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G033082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((531464872927 : Int) * 1099511627776 - (1062929745853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082P00LogUp - q11EdgeS005G033082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1062929745853 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1062929745853 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1062929745853 : Int) = (1 : Int) * 1099511627776 * (1062929745853 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P00LogUp - q11EdgeS005G033082P00LogDown) / q11EdgeS005G033082P00LogDown) = N3.frac (1) (1062929745853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-62985651175192506577932767853291938075052039302761476761750273021488412777264142002404883627913284574319195109466053216398562055973865352 : Int) * 11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 - (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * 1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165) * (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) = (-147223116452520441469323708601441818939503754818830555304080178147352614190440318441458678079064066306242662863940771956512282092596404240629573936515102888933267 : Int) * 1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 * 11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) = N3.frac (-147223116452520441469323708601441818939503754818830555304080178147352614190440318441458678079064066306242662863940771956512282092596404240629573936515102888933267) (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-147223116452520441469323708601441818939503754818830555304080178147352614190440318441458678079064066306242662863940771956512282092596404240629573936515102888933267 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240) * (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 : Int) = (-589266172406807899513240918116172910325644096890593901577419255867751940647643393915311522207234433605617441716753658441951347006714523920736547709801634008694563507594992616739 : Int) * 4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogK : Rat) * L2.hi)) = N3.frac (-589266172406807899513240918116172910325644096890593901577419255867751940647643393915311522207234433605617441716753658441951347006714523920736547709801634008694563507594992616739) (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-62985651175192506577932767853291938075052039302761476761750273021488412777264142002404883627913284574319195109466053216398562055973865352 : Int) * 11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 + (210115730278462167195996518738952649174111397835920750728720191488078943623608015213451143598247144843674697954681322096842750650378296083 : Int) * 1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165) * (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) = (-147223116452520441469161919489127403070762837499401561764216112371018955212379203894012857292473888134528305483370121654982652575171299622615005018514311600949357 : Int) * 1861437642557193993126225106892281392329283154481227746892369545143138502892706255958491298120350204271345795457123539298095115104885140165 * 11301137153725146592525892899640668711290586117395831717100262563986432253117492371618091596657121133185617559144829859713637983589621935513642776894721411252224 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) = N3.frac (-147223116452520441469161919489127403070762837499401561764216112371018955212379203894012857292473888134528305483370121654982652575171299622615005018514311600949357) (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1062929745853 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-147223116452520441469161919489127403070762837499401561764216112371018955212379203894012857292473888134528305483370121654982652575171299622615005018514311600949357 : Int) * 1062929745853 + (1 : Int) * 4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240) * (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) = (-147223116448427096804418758652004952826136173678661150161466370793377742884271082033546899012140409601957430398870998607868181677754549893604912327649645466503277 : Int) * 4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 * 1062929745853 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogUp - q11EdgeS005G033082P00LogDown) / q11EdgeS005G033082P00LogDown)) = N3.frac (-147223116448427096804418758652004952826136173678661150161466370793377742884271082033546899012140409601957430398870998607868181677754549893604912327649645466503277) (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-147223116448427096804418758652004952826136173678661150161466370793377742884271082033546899012140409601957430398870998607868181677754549893604912327649645466503277 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240) * (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 : Int) = (-589266172406417527744899202727130511015569050477850073752797334455820935004911113319324075240889206761742399469506367199237702412962294865426855054597865630172120218962701253341 : Int) * 4350937804184181438122468766361657453846875655197395211083601087134776417450234563072965264712991636276462760270759495989750623682004445172752469104467743332106240 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogUp - q11EdgeS005G033082P00LogDown) / q11EdgeS005G033082P00LogDown)) + ((q11EdgeS005G033082P00LogK : Rat) * L2.lo)) = N3.frac (-589266172406417527744899202727130511015569050477850073752797334455820935004911113319324075240889206761742399469506367199237702412962294865426855054597865630172120218962701253341) (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1561451054189 : Int) * 414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 ≤ (-589266172406807899513240918116172910325644096890593901577419255867751940647643393915311522207234433605617441716753658441951347006714523920736547709801634008694563507594992616739 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-589266172406807899513240918116172910325644096890593901577419255867751940647643393915311522207234433605617441716753658441951347006714523920736547709801634008694563507594992616739 : Int) * 1099511627776 < ((-1561451054189 : Int)+1) * 414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogK : Rat) * L2.hi))) = N3.frac (-1561451054189) 1099511627776 := root129_rdn_cert (-1561451054189 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1561451054187 : Int)-1) * 414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 < (-589266172406417527744899202727130511015569050477850073752797334455820935004911113319324075240889206761742399469506367199237702412962294865426855054597865630172120218962701253341 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-589266172406417527744899202727130511015569050477850073752797334455820935004911113319324075240889206761742399469506367199237702412962294865426855054597865630172120218962701253341 : Int) * 1099511627776 ≤ (-1561451054187 : Int) * 414937763613145965397116543422857041725814404983272095783577069009282724137328583056732679816531337382932926203800153349852621429634518162989851866194509824000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogUp - q11EdgeS005G033082P00LogDown) / q11EdgeS005G033082P00LogDown)) + ((q11EdgeS005G033082P00LogK : Rat) * L2.lo))) = N3.frac (-1561451054187) 1099511627776 := root129_rup_cert (-1561451054187 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082P00LogPositive.lo = N3.frac (-1561451054189) (1099511627776) := by simp only [q11EdgeS005G033082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082P00LogPositive.hi = N3.frac (-1561451054187) (1099511627776) := by simp only [q11EdgeS005G033082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1561451054189 : Int) * 1099511627776 = (-1561451054189 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogK : Rat) * L2.hi))) = q11EdgeS005G033082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1561451054187 : Int) * 1099511627776 = (-1561451054187 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082P00LogY * q11EdgeS005G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P00LogY) * q11EdgeS005G033082P00LogP6) / ((1 : Rat) - (q11EdgeS005G033082P00LogY ^ 2))))) + ((q11EdgeS005G033082P00LogUp - q11EdgeS005G033082P00LogDown) / q11EdgeS005G033082P00LogDown)) + ((q11EdgeS005G033082P00LogK : Rat) * L2.lo))) = q11EdgeS005G033082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082P00LogValue : QI := ⟨((-1561451054189 : Rat) / 1099511627776), ((-1561451054187 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082P00LogValue_exact : logI q11EdgeS005G033082P00LogArgument = q11EdgeS005G033082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P00LogArgument q11EdgeS005G033082P00LogK q11EdgeS005G033082P00LogPositive q11EdgeS005G033082P00LogValue q11EdgeS005G033082P00LogK_exact q11EdgeS005G033082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P00LogArgument = N3.frac (9487391495629835097487008779766794693711454481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (9487391495629835097487008779766794693711454481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P00LogPositive.lo = N3.frac (-1561451054189) (1099511627776) := by simp only [q11EdgeS005G033082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P00LogPositive.hi = N3.frac (-1561451054187) (1099511627776) := by simp only [q11EdgeS005G033082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P00LogValue.lo = N3.frac (-1561451054189) (1099511627776) := by simp only [q11EdgeS005G033082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P00LogValue.hi = N3.frac (-1561451054187) (1099511627776) := by simp only [q11EdgeS005G033082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1561451054189 : Int) * 1099511627776 = (-1561451054189 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P00LogPositive.lo = q11EdgeS005G033082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1561451054187 : Int) * 1099511627776 = (-1561451054187 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P00LogPositive.hi = q11EdgeS005G033082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P00AtanMagnitude : Rat := ((66508772060352776430441 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082P00AtanReduced : Rat := ((66508772060352776430441 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082P00AtanRatio : Rat := ((52550258307561105721764 : Rat) / 484172756092858329291323)
def q11EdgeS005G033082P00AtanDown : Rat := ((119336784907 : Rat) / 1099511627776)
def q11EdgeS005G033082P00AtanUp : Rat := ((29834196227 : Rat) / 274877906944)
def q11EdgeS005G033082P00AtanIndex : Nat := 3
theorem q11EdgeS005G033082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P00AtanArgument = q11EdgeS005G033082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P00AtanArgument = N3.frac (-66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-66508772060352776430441 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P00AtanArgument) = N3.frac (66508772060352776430441) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-66508772060352776430441) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082P00AtanMagnitude = N3.frac (66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (66508772060352776430441 : Int) * 71161609977950000000000 = (66508772060352776430441 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P00AtanArgument) = q11EdgeS005G033082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P00AtanMagnitude = q11EdgeS005G033082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P00AtanMagnitude = N3.frac (66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (66508772060352776430441 : Int) * 1 ≤ (1 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082P00AtanReduced = N3.frac (66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66508772060352776430441 : Int) * 71161609977950000000000 = (66508772060352776430441 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082P00AtanMagnitude = q11EdgeS005G033082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082P00AtanIndex_exact : atIdx q11EdgeS005G033082P00AtanReduced = q11EdgeS005G033082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P00AtanReduced = N3.frac (66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 71161609977950000000000 ≤ (66508772060352776430441 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 71161609977950000000000 ≤ (66508772060352776430441 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 71161609977950000000000 ≤ (66508772060352776430441 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G033082P00AtanIndex]
theorem q11EdgeS005G033082P00AtanRatio_exact : (q11EdgeS005G033082P00AtanReduced - (q11EdgeS005G033082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P00AtanReduced * ((q11EdgeS005G033082P00AtanIndex : Rat) / 4)) = q11EdgeS005G033082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P00AtanReduced = N3.frac (66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G033082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G033082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G033082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((66508772060352776430441 : Int) * 4 - (3 : Int) * 71161609977950000000000) * (71161609977950000000000 : Int) = (13137564576890276430441 : Int) * 71161609977950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P00AtanReduced - ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (13137564576890276430441) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66508772060352776430441 : Int) * (3 : Int) * (284646439911800000000000 : Int) = (199526316181058329291323 : Int) * 71161609977950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P00AtanReduced * ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (199526316181058329291323) (284646439911800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 284646439911800000000000 + (199526316181058329291323 : Int) * 1) * (284646439911800000000000 : Int) = (484172756092858329291323 : Int) * 1 * 284646439911800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P00AtanReduced * ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (484172756092858329291323) (284646439911800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (484172756092858329291323 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (484172756092858329291323 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (13137564576890276430441 : Int) * 284646439911800000000000 * (484172756092858329291323 : Int) = (52550258307561105721764 : Int) * 71161609977950000000000 * (484172756092858329291323 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P00AtanReduced - ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P00AtanReduced * ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (52550258307561105721764) (484172756092858329291323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P00AtanRatio = N3.frac (52550258307561105721764) (484172756092858329291323) := by simp only [q11EdgeS005G033082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (484172756092858329291323 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (484172756092858329291323 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (52550258307561105721764 : Int) * 484172756092858329291323 = (52550258307561105721764 : Int) * 484172756092858329291323 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P00AtanReduced - ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P00AtanReduced * ((q11EdgeS005G033082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P00AtanDown_exact : rdn q11EdgeS005G033082P00AtanRatio = q11EdgeS005G033082P00AtanDown := by
  have hBridge1 : q11EdgeS005G033082P00AtanRatio = N3.frac (52550258307561105721764) (484172756092858329291323) := by simp only [q11EdgeS005G033082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (484172756092858329291323 : Nat) := by decide +kernel
  have hInt3 : (119336784907 : Int) * 484172756092858329291323 ≤ (52550258307561105721764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (52550258307561105721764 : Int) * 1099511627776 < ((119336784907 : Int)+1) * 484172756092858329291323 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P00AtanRatio) = N3.frac (119336784907) 1099511627776 := root129_rdn_cert (119336784907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (119336784907 : Int) * 1099511627776 = (119336784907 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P00AtanRatio) = q11EdgeS005G033082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P00AtanUp_exact : rup q11EdgeS005G033082P00AtanRatio = q11EdgeS005G033082P00AtanUp := by
  have hBridge1 : q11EdgeS005G033082P00AtanRatio = N3.frac (52550258307561105721764) (484172756092858329291323) := by simp only [q11EdgeS005G033082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (484172756092858329291323 : Nat) := by decide +kernel
  have hInt3 : ((119336784908 : Int)-1) * 484172756092858329291323 < (52550258307561105721764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (52550258307561105721764 : Int) * 1099511627776 ≤ (119336784908 : Int) * 484172756092858329291323 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P00AtanRatio) = N3.frac (119336784908) 1099511627776 := root129_rup_cert (119336784908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P00AtanUp = N3.frac (29834196227) (274877906944) := by simp only [q11EdgeS005G033082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (119336784908 : Int) * 274877906944 = (29834196227 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P00AtanRatio) = q11EdgeS005G033082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P00AtanH0 : Rat := ((8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G033082P00AtanH1 : Rat := ((2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G033082P00AtanH2 : Rat := ((1214215752730369850067929517886267272001790146164545280220852053851474083213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G033082P00AtanH3 : Rat := ((143375758321210194873276594538526743944364022113039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G033082P00AtanH4 : Rat := ((13170012601673464674780095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P00AtanP1 : Rat := ((14241268231939582998649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082P00AtanP2 : Rat := ((202813720854051576379978255451188246735825201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082P00AtanP3 : Rat := ((2888324599800267226342865319243815178941740067888720959491083153449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082P00AtanP4 : Rat := ((41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082P00AtanP5 : Rat := ((585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082P00AtanP6 : Rat := ((8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082P00AtanH6_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 6 0 = q11EdgeS005G033082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P00AtanH5_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 5 1 = q11EdgeS005G033082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14241268231939582998649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH6)) = q11EdgeS005G033082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P00AtanDown ^ 2) 5 0 q11EdgeS005G033082P00AtanH6 q11EdgeS005G033082P00AtanH5 q11EdgeS005G033082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0b62cc598b0bd3c : q11EdgeS005G033082P00AtanH4 = N3.frac (13170012601673464674780095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanH4_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 4 2 = q11EdgeS005G033082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH4 = N3.frac (13170012601673464674780095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0b62cc598b0bd3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14241268231939582998649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14241268231939582998649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH5) = N3.frac (-14241268231939582998649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14241268231939582998649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13170012601673464674780095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH5)) = N3.frac (13170012601673464674780095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13170012601673464674780095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13170012601673464674780095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH5)) = q11EdgeS005G033082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P00AtanDown ^ 2) 4 1 q11EdgeS005G033082P00AtanH5 q11EdgeS005G033082P00AtanH4 q11EdgeS005G033082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e680dd9b572393f : q11EdgeS005G033082P00AtanH3 = N3.frac (143375758321210194873276594538526743944364022113039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanH3_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 3 3 = q11EdgeS005G033082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH3 = N3.frac (143375758321210194873276594538526743944364022113039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e680dd9b572393f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P00AtanH4 = N3.frac (13170012601673464674780095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0b62cc598b0bd3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14241268231939582998649 : Int) * (13170012601673464674780095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-187557682078456289841171985769325000224757091655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH4) = N3.frac (-187557682078456289841171985769325000224757091655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-187557682078456289841171985769325000224757091655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143375758321210194873276594538526743944364022113039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH4)) = N3.frac (143375758321210194873276594538526743944364022113039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143375758321210194873276594538526743944364022113039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143375758321210194873276594538526743944364022113039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH4)) = q11EdgeS005G033082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P00AtanDown ^ 2) 3 2 q11EdgeS005G033082P00AtanH4 q11EdgeS005G033082P00AtanH3 q11EdgeS005G033082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4991376e96f6f67b : q11EdgeS005G033082P00AtanH2 = N3.frac (1214215752730369850067929517886267272001790146164545280220852053851474083213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanH2_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 2 4 = q11EdgeS005G033082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH2 = N3.frac (1214215752730369850067929517886267272001790146164545280220852053851474083213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4991376e96f6f67b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P00AtanH3 = N3.frac (143375758321210194873276594538526743944364022113039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e680dd9b572393f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14241268231939582998649 : Int) * (143375758321210194873276594538526743944364022113039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2041852632210098066659130025715051893331238874051731551484208728862284311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH3) = N3.frac (-2041852632210098066659130025715051893331238874051731551484208728862284311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2041852632210098066659130025715051893331238874051731551484208728862284311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214215752730369850067929517886267272001790146164545280220852053851474083213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH3)) = N3.frac (1214215752730369850067929517886267272001790146164545280220852053851474083213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214215752730369850067929517886267272001790146164545280220852053851474083213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214215752730369850067929517886267272001790146164545280220852053851474083213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH3)) = q11EdgeS005G033082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P00AtanDown ^ 2) 2 3 q11EdgeS005G033082P00AtanH3 q11EdgeS005G033082P00AtanH2 q11EdgeS005G033082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a982f94a9aaa99c1 : q11EdgeS005G033082P00AtanH1 = N3.frac (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanH1_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 1 5 = q11EdgeS005G033082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH1 = N3.frac (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a982f94a9aaa99c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P00AtanH2 = N3.frac (1214215752730369850067929517886267272001790146164545280220852053851474083213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4991376e96f6f67b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14241268231939582998649 : Int) * (1214215752730369850067929517886267272001790146164545280220852053851474083213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17291972226079624132609891447918490124696489667266896104199516478823547215516705754977178692579237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH2) = N3.frac (-17291972226079624132609891447918490124696489667266896104199516478823547215516705754977178692579237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17291972226079624132609891447918490124696489667266896104199516478823547215516705754977178692579237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH2)) = N3.frac (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH2)) = q11EdgeS005G033082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P00AtanDown ^ 2) 1 4 q11EdgeS005G033082P00AtanH2 q11EdgeS005G033082P00AtanH1 q11EdgeS005G033082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_adc0b9b2d947d710 : q11EdgeS005G033082P00AtanH0 = N3.frac (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanH0_exact : hsum (-q11EdgeS005G033082P00AtanDown ^ 2) 0 6 = q11EdgeS005G033082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge8 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (-14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P00AtanH0 = N3.frac (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adc0b9b2d947d710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P00AtanH1 = N3.frac (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a982f94a9aaa99c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14241268231939582998649 : Int) * (2449773054262571521033640179177914202241427233654667053184633540555840236061123129521544031719166043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34887875173131164047195274507150193840780620932559668766651493859659859982412451521862541343476479239961063134327475675907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH1) = N3.frac (-34887875173131164047195274507150193840780620932559668766651493859659859982412451521862541343476479239961063134327475675907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34887875173131164047195274507150193840780620932559668766651493859659859982412451521862541343476479239961063134327475675907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH1)) = N3.frac (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P00AtanDown ^ 2)) * q11EdgeS005G033082P00AtanH1)) = q11EdgeS005G033082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P00AtanDown ^ 2) 0 5 q11EdgeS005G033082P00AtanH1 q11EdgeS005G033082P00AtanH0 q11EdgeS005G033082P00AtanH1_exact hBridge33
theorem q11EdgeS005G033082P00AtanP0_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ceabf3644e024d5 : q11EdgeS005G033082P00AtanP1 = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanP1_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP1 = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ceabf3644e024d5
  have hBridge2 : q11EdgeS005G033082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge10 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14241268231939582998649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P00AtanP0 * (q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14241268231939582998649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14241268231939582998649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P00AtanP0 * (q11EdgeS005G033082P00AtanDown ^ 2)) = q11EdgeS005G033082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00AtanDown ^ 2) 0 q11EdgeS005G033082P00AtanP0 q11EdgeS005G033082P00AtanP1 q11EdgeS005G033082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82af2e565201799a : q11EdgeS005G033082P00AtanP2 = N3.frac (202813720854051576379978255451188246735825201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanP2_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP2 = N3.frac (202813720854051576379978255451188246735825201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82af2e565201799a
  have hBridge2 : q11EdgeS005G033082P00AtanP1 = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ceabf3644e024d5
  have hBridge3 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge10 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14241268231939582998649 : Int) * (14241268231939582998649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (202813720854051576379978255451188246735825201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P00AtanP1 * (q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (202813720854051576379978255451188246735825201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202813720854051576379978255451188246735825201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (202813720854051576379978255451188246735825201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P00AtanP1 * (q11EdgeS005G033082P00AtanDown ^ 2)) = q11EdgeS005G033082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00AtanDown ^ 2) 1 q11EdgeS005G033082P00AtanP1 q11EdgeS005G033082P00AtanP2 q11EdgeS005G033082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d998c2bc0c8594c : q11EdgeS005G033082P00AtanP3 = N3.frac (2888324599800267226342865319243815178941740067888720959491083153449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanP3_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP3 = N3.frac (2888324599800267226342865319243815178941740067888720959491083153449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d998c2bc0c8594c
  have hBridge2 : q11EdgeS005G033082P00AtanP2 = N3.frac (202813720854051576379978255451188246735825201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82af2e565201799a
  have hBridge3 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge10 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202813720854051576379978255451188246735825201 : Int) * (14241268231939582998649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2888324599800267226342865319243815178941740067888720959491083153449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P00AtanP2 * (q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (2888324599800267226342865319243815178941740067888720959491083153449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2888324599800267226342865319243815178941740067888720959491083153449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2888324599800267226342865319243815178941740067888720959491083153449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P00AtanP2 * (q11EdgeS005G033082P00AtanDown ^ 2)) = q11EdgeS005G033082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00AtanDown ^ 2) 2 q11EdgeS005G033082P00AtanP2 q11EdgeS005G033082P00AtanP3 q11EdgeS005G033082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d801ab330c2964d6 : q11EdgeS005G033082P00AtanP4 = N3.frac (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanP4_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP4 = N3.frac (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d801ab330c2964d6
  have hBridge2 : q11EdgeS005G033082P00AtanP3 = N3.frac (2888324599800267226342865319243815178941740067888720959491083153449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d998c2bc0c8594c
  have hBridge3 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge10 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2888324599800267226342865319243815178941740067888720959491083153449 : Int) * (14241268231939582998649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P00AtanP3 * (q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P00AtanP3 * (q11EdgeS005G033082P00AtanDown ^ 2)) = q11EdgeS005G033082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00AtanDown ^ 2) 3 q11EdgeS005G033082P00AtanP3 q11EdgeS005G033082P00AtanP4 q11EdgeS005G033082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0c808f60537e067 : q11EdgeS005G033082P00AtanP5 = N3.frac (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanP5_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP5 = N3.frac (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0c808f60537e067
  have hBridge2 : q11EdgeS005G033082P00AtanP4 = N3.frac (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d801ab330c2964d6
  have hBridge3 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge10 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41133405366665155284379142131457365453560433579660647695080997714556390145013618426690401 : Int) * (14241268231939582998649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P00AtanP4 * (q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P00AtanP4 * (q11EdgeS005G033082P00AtanDown ^ 2)) = q11EdgeS005G033082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00AtanDown ^ 2) 4 q11EdgeS005G033082P00AtanP4 q11EdgeS005G033082P00AtanP5 q11EdgeS005G033082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef59b7d9383349f5 : q11EdgeS005G033082P00AtanP6 = N3.frac (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanP6_exact : (q11EdgeS005G033082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P00AtanP6 = N3.frac (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef59b7d9383349f5
  have hBridge2 : q11EdgeS005G033082P00AtanP5 = N3.frac (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0c808f60537e067
  have hBridge3 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119336784907 : Int) * (119336784907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14241268231939582998649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P00AtanDown ^ 2) = (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanDown) := pow_two q11EdgeS005G033082P00AtanDown
  have hBridge10 : (q11EdgeS005G033082P00AtanDown ^ 2) = N3.frac (14241268231939582998649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585791859119781630725166563342955587076851993361960561917158532301261279269805535971638857790242279548324268249 : Int) * (14241268231939582998649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P00AtanP5 * (q11EdgeS005G033082P00AtanDown ^ 2)) = N3.frac (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P00AtanP5 * (q11EdgeS005G033082P00AtanDown ^ 2)) = q11EdgeS005G033082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P00AtanDown ^ 2) 5 q11EdgeS005G033082P00AtanP5 q11EdgeS005G033082P00AtanP6 q11EdgeS005G033082P00AtanP5_exact hBridge19
def q11EdgeS005G033082P00AtanSeries : QI := ⟨((16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773 : Rat) / (45045 * 2 ^ 520)), ((16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G033082P00AtanShifted : QI := ⟨((11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G033082P00AtanPositive : QI := ⟨((11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G033082P00AtanValue : QI := ⟨((-826408421197 : Rat) / 1099511627776), ((-826408421195 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_29da43015975f2c5 : q11EdgeS005G033082P00AtanSeries.lo = N3.frac (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a05fa14741c722ce : q11EdgeS005G033082P00AtanSeries.hi = N3.frac (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanSeries_exact : atser q11EdgeS005G033082P00AtanRatio = q11EdgeS005G033082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P00AtanRatio q11EdgeS005G033082P00AtanDown q11EdgeS005G033082P00AtanUp q11EdgeS005G033082P00AtanH0 q11EdgeS005G033082P00AtanP6 q11EdgeS005G033082P00AtanSeries
    q11EdgeS005G033082P00AtanDown_exact q11EdgeS005G033082P00AtanUp_exact q11EdgeS005G033082P00AtanH0_exact q11EdgeS005G033082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P00AtanDown = N3.frac (119336784907) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P00AtanUp = N3.frac (29834196227) (274877906944) := by simp only [q11EdgeS005G033082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P00AtanH0 = N3.frac (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adc0b9b2d947d710
  have hBridge7 : q11EdgeS005G033082P00AtanP6 = N3.frac (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef59b7d9383349f5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119336784907 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (119336784907 : Int) * (8912607952398007099110564656483285950711649951220699803191583176553684150305942287869858607772201106685443427751242588871933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1063601978175738668042016485422062238540651173807901694499491193653186810983475293051480791884213641922468122045466831530187700190315231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanH0) = N3.frac (1063601978175738668042016485422062238540651173807901694499491193653186810983475293051480791884213641922468122045466831530187700190315231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119336784907 : Int) * (8342418993811373832879625052990301751857290660850808662643922207468340423800635256401985889064637311346016545571041538783414080595601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) = N3.frac (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) / (13 : Rat)) = N3.frac (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1063601978175738668042016485422062238540651173807901694499491193653186810983475293051480791884213641922468122045466831530187700190315231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanH0) - ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) / (13 : Rat))) = N3.frac (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1063601978175738668042016485422062238540651173807901694499491193653186810983475293051480791884213641922468122045466831530187700190315231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (995557461068539283224523979371512117318418783353732838990950070403489970167349633043204584770955786244066367150074547601758584595152398987394107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16715606611731445022913369441214976808589607848227025138773759281322255954833161214819578551725765549705008220918581456047653590697271044981395653846179473947283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanH0) + ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) / (13 : Rat))) = N3.frac (16715606611731445022913369441214976808589607848227025138773759281322255954833161214819578551725765549705008220918581456047653590697271044981395653846179473947283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((29834196227 : Int) * 1099511627776 - (119336784907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P00AtanUp - q11EdgeS005G033082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16715606611731445022913369441214976808589607848227025138773759281322255954833161214819578551725765549705008220918581456047653590697271044981395653846179473947283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanH0) + ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P00AtanUp - q11EdgeS005G033082P00AtanDown)) = N3.frac (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P00AtanSeries.lo = N3.frac (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29da43015975f2c5
  have hBridge52 : q11EdgeS005G033082P00AtanSeries.hi = N3.frac (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a05fa14741c722ce
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanH0) - ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) / (13 : Rat))) = q11EdgeS005G033082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanH0) + ((q11EdgeS005G033082P00AtanDown * q11EdgeS005G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P00AtanUp - q11EdgeS005G033082P00AtanDown)) = q11EdgeS005G033082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_144258a9c596a679 : q11EdgeS005G033082P00AtanShifted.lo = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45e0389482e6dd85 : q11EdgeS005G033082P00AtanShifted.hi = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanShifted_exact : atanS q11EdgeS005G033082P00AtanReduced = q11EdgeS005G033082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P00AtanReduced q11EdgeS005G033082P00AtanRatio q11EdgeS005G033082P00AtanIndex q11EdgeS005G033082P00AtanSeries q11EdgeS005G033082P00AtanShifted
    q11EdgeS005G033082P00AtanIndex_exact q11EdgeS005G033082P00AtanRatio_exact q11EdgeS005G033082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P00AtanSeries.lo = N3.frac (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29da43015975f2c5
  have hBridge9 : q11EdgeS005G033082P00AtanSeries.hi = N3.frac (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a05fa14741c722ce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16715606611724545809708164463982230857412563269254008496605117912748048670845265029326318818768776141932545497319910076123303574082390857990151247721196832785773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G033082P00AtanSeries.lo) = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16715606611872064186362353311277560855805641024469470742110102906812706680079486084794714894084084738117503216759475860160017352025596499045869194657801314925203 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G033082P00AtanSeries.hi) = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P00AtanShifted.lo = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_144258a9c596a679
  have hBridge21 : q11EdgeS005G033082P00AtanShifted.hi = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e0389482e6dd85
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G033082P00AtanSeries.lo) = q11EdgeS005G033082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G033082P00AtanSeries.hi) = q11EdgeS005G033082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1f62b9f53f908da4 : q11EdgeS005G033082P00AtanPositive.lo = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0887f8ab527e57e : q11EdgeS005G033082P00AtanPositive.hi = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P00AtanPositive_exact : atanP q11EdgeS005G033082P00AtanMagnitude = q11EdgeS005G033082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P00AtanMagnitude q11EdgeS005G033082P00AtanReduced q11EdgeS005G033082P00AtanShifted q11EdgeS005G033082P00AtanPositive
    q11EdgeS005G033082P00AtanReduced_exact q11EdgeS005G033082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P00AtanMagnitude = N3.frac (66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (66508772060352776430441 : Int) * 1 ≤ (1 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P00AtanShifted.lo = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_144258a9c596a679
  have hBridge10 : q11EdgeS005G033082P00AtanShifted.hi = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e0389482e6dd85
  have hBridge11 : q11EdgeS005G033082P00AtanPositive.lo = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f62b9f53f908da4
  have hBridge12 : q11EdgeS005G033082P00AtanPositive.hi = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0887f8ab527e57e
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G033082P00AtanShifted.lo = q11EdgeS005G033082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G033082P00AtanShifted.hi = q11EdgeS005G033082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G033082P00AtanValue_exact : atanI q11EdgeS005G033082P00AtanArgument = q11EdgeS005G033082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P00AtanArgument q11EdgeS005G033082P00AtanMagnitude q11EdgeS005G033082P00AtanPositive q11EdgeS005G033082P00AtanValue
    q11EdgeS005G033082P00AtanMagnitude_exact q11EdgeS005G033082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P00AtanArgument = N3.frac (-66508772060352776430441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-66508772060352776430441 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P00AtanPositive.lo = N3.frac (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f62b9f53f908da4
  have hBridge10 : q11EdgeS005G033082P00AtanPositive.hi = N3.frac (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0887f8ab527e57e
  have hBridge11 : (-q11EdgeS005G033082P00AtanPositive.hi) = N3.frac (-11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-826408421197 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11662660294322495545139659707659813402861790620771976070179176727721163937028894911954326382463718030640105782236278636679579642238134528404757134932452710542454905480281063424 rfl
  have hInt14 : (-11082540593701021720552674564194732103784450317259108048835878689731131899479971354974343294314598769244808488186359942756468614547460796440739729186434690678650608891491670051 : Int) * 1099511627776 < ((-826408421197 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3082327698945675508334753281700106978298073475629009274048309239867870748875961620517363748418317245246063286416315703181439489872806224603961217593891481457545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P00AtanPositive.hi)) = N3.frac (-826408421197) 1099511627776 := root129_rdn_cert (-826408421197 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P00AtanPositive.lo) = N3.frac (-11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-826408421195 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12386095249120882715835904042897939613279984705257345775098761208252269778470944592172912596387200333104130962617257932434996235357237275653316187148914771848220609948644540415 rfl
  have hInt19 : (-11082540593686953271836625250401967282188423170351037205688511608030603220078830392494951960575949181173091410077919219885528412395540452213820647793066150844656821264062982109 : Int) * 1099511627776 ≤ (-826408421195 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2358892744147288337638508946461980767879879391143639569128724759336764907433911940298777534494834942782038106035336407426022896753703477355402165377429420151779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P00AtanPositive.lo)) = N3.frac (-826408421195) 1099511627776 := root129_rup_cert (-826408421195 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P00AtanValue.lo = N3.frac (-826408421197) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P00AtanValue.hi = N3.frac (-826408421195) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-826408421197 : Int) * 1099511627776 = (-826408421197 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P00AtanPositive.hi)) = q11EdgeS005G033082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-826408421195 : Int) * 1099511627776 = (-826408421195 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P00AtanPositive.lo)) = q11EdgeS005G033082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P00 : EV := ⟨⟨((167172029919 : Rat) / 549755813888), ((334344059841 : Rat) / 1099511627776)⟩, ⟨((-1561451054189 : Rat) / 2199023255552), ((-1561451054187 : Rat) / 2199023255552)⟩, ⟨((-826408421197 : Rat) / 1099511627776), ((-826408421195 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082P00AtU_exact : edge q11EdgeS005G033082P00U q11EdgeS005G033082Y = q11EdgeS005G033082P00 := by
  refine q11Edge082_exact q11EdgeS005G033082P00U q11EdgeS005G033082Y q11EdgeS005G033082P00LogArgument q11EdgeS005G033082P00AtanArgument q11EdgeS005G033082P00LogValue q11EdgeS005G033082P00AtanValue q11EdgeS005G033082P00
    q11EdgeS005G033082P00LogArgument_exact q11EdgeS005G033082P00AtanArgument_exact q11EdgeS005G033082P00LogValue_exact q11EdgeS005G033082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P00U = N3.frac (-66508772060352776430441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-66508772060352776430441 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P00LogValue.lo = N3.frac (-1561451054189) (1099511627776) := by simp only [q11EdgeS005G033082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P00LogValue.hi = N3.frac (-1561451054187) (1099511627776) := by simp only [q11EdgeS005G033082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1561451054189 : Int) * (2199023255552 : Int) = (-1561451054189 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) = N3.frac (-1561451054189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1561451054187 : Int) * (2199023255552 : Int) = (-1561451054187 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) = N3.frac (-1561451054187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P00AtanValue.lo = N3.frac (-826408421197) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P00AtanValue.hi = N3.frac (-826408421195) (1099511627776) := by simp only [q11EdgeS005G033082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1561451054187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3760474309739 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3760474309739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-66508772060352776430441 : Int) * (-3760474309739 : Int) * (435693280196511936660845530972160000 : Int) = (250104528705243595796094807822364899 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) - (1 : Rat))) = N3.frac (250104528705243595796094807822364899) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-826408421197 : Int) * (340385375153524950516285571072 : Int) = (-91888365237053658566572109375 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.lo) = N3.frac (-91888365237053658566572109375) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((250104528705243595796094807822364899 : Int) * 340385375153524950516285571072 + (-91888365237053658566572109375 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (132487421201814912830882507822364899 : Int) * 435693280196511936660845530972160000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.lo)) = N3.frac (132487421201814912830882507822364899) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1561451054189 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3760474309741 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) - (1 : Rat)) = N3.frac (-3760474309741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-66508772060352776430441 : Int) * (-3760474309741 : Int) * (435693280196511936660845530972160000 : Int) = (250104528705376613340215513375225781 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) - (1 : Rat))) = N3.frac (250104528705376613340215513375225781) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-826408421195 : Int) * (340385375153524950516285571072 : Int) = (-91888365236831278535391015625 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.hi) = N3.frac (-91888365236831278535391015625) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((250104528705376613340215513375225781 : Int) * 340385375153524950516285571072 + (-91888365236831278535391015625 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (132487421202232576814915013375225781 : Int) * 435693280196511936660845530972160000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.hi)) = N3.frac (132487421202232576814915013375225781) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt79 : (334344059838 : Int) * 435693280196511936660845530972160000 ≤ (132487421201814912830882507822364899 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (132487421201814912830882507822364899 : Int) * 1099511627776 < ((334344059838 : Int)+1) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.lo))) = N3.frac (334344059838) 1099511627776 := root129_rdn_cert (334344059838 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt83 : ((334344059841 : Int)-1) * 435693280196511936660845530972160000 < (132487421202232576814915013375225781 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (132487421202232576814915013375225781 : Int) * 1099511627776 ≤ (334344059841 : Int) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.hi))) = N3.frac (334344059841) 1099511627776 := root129_rup_cert (334344059841 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P00.g.lo = N3.frac (167172029919) (549755813888) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (334344059838 : Int) * 549755813888 = (167172029919 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.lo))) = q11EdgeS005G033082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P00.g.hi = N3.frac (334344059841) (1099511627776) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (334344059841 : Int) * 1099511627776 = (334344059841 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P00AtanValue.hi))) = q11EdgeS005G033082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P00.l.lo = N3.frac (-1561451054189) (2199023255552) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1561451054189 : Int) * 2199023255552 = (-1561451054189 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.lo) = q11EdgeS005G033082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P00.l.hi = N3.frac (-1561451054187) (2199023255552) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1561451054187 : Int) * 2199023255552 = (-1561451054187 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P00LogValue.hi) = q11EdgeS005G033082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P00.a.lo = N3.frac (-826408421197) (1099511627776) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-826408421197 : Int) * 1099511627776 = (-826408421197 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P00AtanValue.lo = q11EdgeS005G033082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P00.a.hi = N3.frac (-826408421195) (1099511627776) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-826408421195 : Int) * 1099511627776 = (-826408421195 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P00AtanValue.hi = q11EdgeS005G033082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P00_exact : edge (q11EdgeS005G033082X - pinnedEdge 0) q11EdgeS005G033082Y = q11EdgeS005G033082P00 := by
  rw [q11EdgeS005G033082P00U_exact]
  exact q11EdgeS005G033082P00AtU_exact

end Li2Lean.P0.Q11Data
end
