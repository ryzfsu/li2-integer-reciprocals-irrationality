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

def q11EdgeS005G033082E2U : Rat := ((-413236910755048825289191 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082E2LogArgument : Rat := ((175828719145030060492855221550207274584781434481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082E2AtanArgument : Rat := ((-413236910755048825289191 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082E2U_exact : q11EdgeS005G033082X - 2 = q11EdgeS005G033082E2U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 1 - (2 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (-413236910755048825289191 : Int) * 198130364968397742205000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - (2 : Rat)) = N3.frac (-413236910755048825289191) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082E2U = N3.frac (-413236910755048825289191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-413236910755048825289191 : Int) * 198130364968397742205000 = (-413236910755048825289191 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - (2 : Rat)) = q11EdgeS005G033082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082E2LogArgument_exact : q11EdgeS005G033082E2U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082E2LogArgument := by
  have hBridge1 : q11EdgeS005G033082E2U = N3.frac (-413236910755048825289191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-413236910755048825289191 : Int) * (-413236910755048825289191 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (170764744410376187493369019050207274584781434481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2U * q11EdgeS005G033082E2U) = N3.frac (170764744410376187493369019050207274584781434481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2U ^ 2) = (q11EdgeS005G033082E2U * q11EdgeS005G033082E2U) := pow_two q11EdgeS005G033082E2U
  have hBridge8 : (q11EdgeS005G033082E2U ^ 2) = N3.frac (170764744410376187493369019050207274584781434481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((170764744410376187493369019050207274584781434481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (175828719145030060492855221550207274584781434481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082E2U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (175828719145030060492855221550207274584781434481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082E2LogArgument = N3.frac (175828719145030060492855221550207274584781434481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (175828719145030060492855221550207274584781434481 : Int) * 39255641522510491257503812347741638262025000000 = (175828719145030060492855221550207274584781434481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082E2U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082E2AtanArgument_exact : q11EdgeS005G033082E2U / q11EdgeS005G033082Y = q11EdgeS005G033082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G033082E2U = N3.frac (-413236910755048825289191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-413236910755048825289191 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-413236910755048825289191 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2U / q11EdgeS005G033082Y) = N3.frac (-413236910755048825289191) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082E2AtanArgument = N3.frac (-413236910755048825289191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-413236910755048825289191 : Int) * 71161609977950000000000 = (-413236910755048825289191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082E2U / q11EdgeS005G033082Y) = q11EdgeS005G033082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082E2LogK : Int := 2
def q11EdgeS005G033082E2LogDown : Rat := ((1231197056645 : Rat) / 1099511627776)
def q11EdgeS005G033082E2LogUp : Rat := ((615598528323 : Rat) / 549755813888)
def q11EdgeS005G033082E2LogY : Rat := ((131685428869 : Rat) / 2330708684421)
theorem q11EdgeS005G033082E2LogK_exact : logRed q11EdgeS005G033082E2LogArgument = q11EdgeS005G033082E2LogK := by
  have hBridge1 : q11EdgeS005G033082E2LogArgument = N3.frac (175828719145030060492855221550207274584781434481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18368855963320887748995436096336031136488403921 : Int) * 175828719145030060492855221550207274584781434481 + (-82275369626508332100705150322359200755969483301 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082E2LogArgument.num = (175828719145030060492855221550207274584781434481 : Int) ∧ q11EdgeS005G033082E2LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (18368855963320887748995436096336031136488403921) (-82275369626508332100705150322359200755969483301) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 175828719145030060492855221550207274584781434481 := by decide +kernel
  have hInt6 : (175828719145030060492855221550207274584781434481 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 175828719145030060492855221550207274584781434481 = 156 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (157022566090041965030015249390966553048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175828719145030060492855221550207274584781434481 : Int) * 1 * (157022566090041965030015249390966553048100000000 : Int) = (175828719145030060492855221550207274584781434481 : Int) * 39255641522510491257503812347741638262025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082E2LogArgument / pow2z (2 : Int)) = N3.frac (175828719145030060492855221550207274584781434481) (157022566090041965030015249390966553048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (157022566090041965030015249390966553048100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (175828719145030060492855221550207274584781434481 : Int) * 3 ≤ (4 : Int) * 157022566090041965030015249390966553048100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (157022566090041965030015249390966553048100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 157022566090041965030015249390966553048100000000 ≤ (175828719145030060492855221550207274584781434481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (156 : Int) - 154 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175828719145030060492855221550207274584781434481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G033082E2LogDown_exact : rdn (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK) = q11EdgeS005G033082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G033082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G033082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogArgument = N3.frac (175828719145030060492855221550207274584781434481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (157022566090041965030015249390966553048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175828719145030060492855221550207274584781434481 : Int) * 1 * (157022566090041965030015249390966553048100000000 : Int) = (175828719145030060492855221550207274584781434481 : Int) * 39255641522510491257503812347741638262025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK) = N3.frac (175828719145030060492855221550207274584781434481) (157022566090041965030015249390966553048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (157022566090041965030015249390966553048100000000 : Nat) := by decide +kernel
  have hInt17 : (1231197056645 : Int) * 157022566090041965030015249390966553048100000000 ≤ (175828719145030060492855221550207274584781434481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (175828719145030060492855221550207274584781434481 : Int) * 1099511627776 < ((1231197056645 : Int)+1) * 157022566090041965030015249390966553048100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK)) = N3.frac (1231197056645) 1099511627776 := root129_rdn_cert (1231197056645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082E2LogDown = N3.frac (1231197056645) (1099511627776) := by simp only [q11EdgeS005G033082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1231197056645 : Int) * 1099511627776 = (1231197056645 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK)) = q11EdgeS005G033082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082E2LogUp_exact : rup (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK) = q11EdgeS005G033082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G033082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G033082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogArgument = N3.frac (175828719145030060492855221550207274584781434481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (157022566090041965030015249390966553048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175828719145030060492855221550207274584781434481 : Int) * 1 * (157022566090041965030015249390966553048100000000 : Int) = (175828719145030060492855221550207274584781434481 : Int) * 39255641522510491257503812347741638262025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK) = N3.frac (175828719145030060492855221550207274584781434481) (157022566090041965030015249390966553048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (157022566090041965030015249390966553048100000000 : Nat) := by decide +kernel
  have hInt17 : ((1231197056646 : Int)-1) * 157022566090041965030015249390966553048100000000 < (175828719145030060492855221550207274584781434481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (175828719145030060492855221550207274584781434481 : Int) * 1099511627776 ≤ (1231197056646 : Int) * 157022566090041965030015249390966553048100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK)) = N3.frac (1231197056646) 1099511627776 := root129_rup_cert (1231197056646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082E2LogUp = N3.frac (615598528323) (549755813888) := by simp only [q11EdgeS005G033082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1231197056646 : Int) * 549755813888 = (615598528323 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082E2LogArgument / pow2z q11EdgeS005G033082E2LogK)) = q11EdgeS005G033082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082E2LogY_exact : logCoordinate q11EdgeS005G033082E2LogDown = q11EdgeS005G033082E2LogY := by
  have hBridge1 : q11EdgeS005G033082E2LogDown = N3.frac (1231197056645) (1099511627776) := by simp only [q11EdgeS005G033082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1231197056645 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (131685428869 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082E2LogDown - (1 : Rat)) = N3.frac (131685428869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1231197056645 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2330708684421 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082E2LogDown + (1 : Rat)) = N3.frac (2330708684421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (131685428869 : Int) * 1099511627776 * (2330708684421 : Int) = (131685428869 : Int) * 1099511627776 * (2330708684421 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082E2LogDown - (1 : Rat)) / (q11EdgeS005G033082E2LogDown + (1 : Rat))) = N3.frac (131685428869) (2330708684421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082E2LogDown = ((q11EdgeS005G033082E2LogDown - (1 : Rat)) / (q11EdgeS005G033082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082E2LogDown = N3.frac (131685428869) (2330708684421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (131685428869 : Int) * 2330708684421 = (131685428869 : Int) * 2330708684421 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082E2LogDown = q11EdgeS005G033082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082E2LogH0 : Rat := ((202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188 : Rat) / 202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265)
def q11EdgeS005G033082E2LogH1 : Rat := ((12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043 : Rat) / 37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665)
def q11EdgeS005G033082E2LogH2 : Rat := ((1374572936942107189102280579870009973181411301654741431145569140777622234208 : Rat) / 6857190051787027200468236551214214390689744684025829343779001166459697480065)
def q11EdgeS005G033082E2LogH3 : Rat := ((36156128853195193497101778482117993166244728558799 : Rat) / 252464426958720175589823187479440504841538397604693)
def q11EdgeS005G033082E2LogH4 : Rat := ((739633359970097115762100 : Rat) / 6639359187554461583239739)
def q11EdgeS005G033082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082E2LogP1 : Rat := ((17341052176412458619161 : Rat) / 5432202971635468568105241)
def q11EdgeS005G033082E2LogP2 : Rat := ((300712090585059267846793750801192198836343921 : Rat) / 29508829125045215328680632302791747319140851668081)
def q11EdgeS005G033082E2LogP3 : Rat := ((5214664052913582423431340701187649919181830090906025860677356470281 : Rat) / 160297949262553882608348386911501115626513512094110296348080546748408512521)
def q11EdgeS005G033082E2LogP4 : Rat := ((90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241 : Rat) / 870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561)
def q11EdgeS005G033082E2LogP5 : Rat := ((1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801 : Rat) / 4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201)
def q11EdgeS005G033082E2LogP6 : Rat := ((27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961 : Rat) / 25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441)
theorem q11EdgeS005G033082E2LogH6_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 6 0 = q11EdgeS005G033082E2LogH6 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082E2LogH5_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 5 1 = q11EdgeS005G033082E2LogH5 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17341052176412458619161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5432202971635468568105241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH6)) = q11EdgeS005G033082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 5 0 q11EdgeS005G033082E2LogH6 q11EdgeS005G033082E2LogH5 q11EdgeS005G033082E2LogH6_exact hBridge32
theorem q11EdgeS005G033082E2LogH4_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 4 2 = q11EdgeS005G033082E2LogH4 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH4 = N3.frac (739633359970097115762100) (6639359187554461583239739) := by simp only [q11EdgeS005G033082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59754232687990154249157651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17341052176412458619161 : Int) * (1 : Int) * (59754232687990154249157651 : Int) = (17341052176412458619161 : Int) * 5432202971635468568105241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH5) = N3.frac (17341052176412458619161) (59754232687990154249157651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59754232687990154249157651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6639359187554461583239739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59754232687990154249157651 + (17341052176412458619161 : Int) * 9) * (6639359187554461583239739 : Int) = (739633359970097115762100 : Int) * 9 * 59754232687990154249157651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH5)) = N3.frac (739633359970097115762100) (6639359187554461583239739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6639359187554461583239739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6639359187554461583239739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (739633359970097115762100 : Int) * 6639359187554461583239739 = (739633359970097115762100 : Int) * 6639359187554461583239739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH5)) = q11EdgeS005G033082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 4 1 q11EdgeS005G033082E2LogH5 q11EdgeS005G033082E2LogH4 q11EdgeS005G033082E2LogH5_exact hBridge32
theorem q11EdgeS005G033082E2LogH3_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 3 3 = q11EdgeS005G033082E2LogH3 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH3 = N3.frac (36156128853195193497101778482117993166244728558799) (252464426958720175589823187479440504841538397604693) := by simp only [q11EdgeS005G033082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E2LogH4 = N3.frac (739633359970097115762100) (6639359187554461583239739) := by simp only [q11EdgeS005G033082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6639359187554461583239739 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36066346708388596512831883925634357834505485372099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17341052176412458619161 : Int) * (739633359970097115762100 : Int) * (36066346708388596512831883925634357834505485372099 : Int) = (12826020686656712038556365211947904534177598100 : Int) * 5432202971635468568105241 * 6639359187554461583239739 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH4) = N3.frac (12826020686656712038556365211947904534177598100) (36066346708388596512831883925634357834505485372099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36066346708388596512831883925634357834505485372099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (252464426958720175589823187479440504841538397604693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36066346708388596512831883925634357834505485372099 + (12826020686656712038556365211947904534177598100 : Int) * 7) * (252464426958720175589823187479440504841538397604693 : Int) = (36156128853195193497101778482117993166244728558799 : Int) * 7 * 36066346708388596512831883925634357834505485372099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH4)) = N3.frac (36156128853195193497101778482117993166244728558799) (252464426958720175589823187479440504841538397604693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252464426958720175589823187479440504841538397604693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (252464426958720175589823187479440504841538397604693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36156128853195193497101778482117993166244728558799 : Int) * 252464426958720175589823187479440504841538397604693 = (36156128853195193497101778482117993166244728558799 : Int) * 252464426958720175589823187479440504841538397604693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH4)) = q11EdgeS005G033082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 3 2 q11EdgeS005G033082E2LogH4 q11EdgeS005G033082E2LogH3 q11EdgeS005G033082E2LogH4_exact hBridge32
theorem q11EdgeS005G033082E2LogH2_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 2 4 = q11EdgeS005G033082E2LogH2 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH2 = N3.frac (1374572936942107189102280579870009973181411301654741431145569140777622234208) (6857190051787027200468236551214214390689744684025829343779001166459697480065) := by simp only [q11EdgeS005G033082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E2LogH3 = N3.frac (36156128853195193497101778482117993166244728558799) (252464426958720175589823187479440504841538397604693) := by simp only [q11EdgeS005G033082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (252464426958720175589823187479440504841538397604693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1371438010357405440093647310242842878137948936805165868755800233291939496013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17341052176412458619161 : Int) * (36156128853195193497101778482117993166244728558799 : Int) * (1371438010357405440093647310242842878137948936805165868755800233291939496013 : Int) = (626985316940349801726653925433419008692472969915112477953781497136547639 : Int) * 5432202971635468568105241 * 252464426958720175589823187479440504841538397604693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH3) = N3.frac (626985316940349801726653925433419008692472969915112477953781497136547639) (1371438010357405440093647310242842878137948936805165868755800233291939496013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1371438010357405440093647310242842878137948936805165868755800233291939496013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6857190051787027200468236551214214390689744684025829343779001166459697480065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1371438010357405440093647310242842878137948936805165868755800233291939496013 + (626985316940349801726653925433419008692472969915112477953781497136547639 : Int) * 5) * (6857190051787027200468236551214214390689744684025829343779001166459697480065 : Int) = (1374572936942107189102280579870009973181411301654741431145569140777622234208 : Int) * 5 * 1371438010357405440093647310242842878137948936805165868755800233291939496013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH3)) = N3.frac (1374572936942107189102280579870009973181411301654741431145569140777622234208) (6857190051787027200468236551214214390689744684025829343779001166459697480065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6857190051787027200468236551214214390689744684025829343779001166459697480065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6857190051787027200468236551214214390689744684025829343779001166459697480065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1374572936942107189102280579870009973181411301654741431145569140777622234208 : Int) * 6857190051787027200468236551214214390689744684025829343779001166459697480065 = (1374572936942107189102280579870009973181411301654741431145569140777622234208 : Int) * 6857190051787027200468236551214214390689744684025829343779001166459697480065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH3)) = q11EdgeS005G033082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 2 3 q11EdgeS005G033082E2LogH3 q11EdgeS005G033082E2LogH2 q11EdgeS005G033082E2LogH3_exact hBridge32
theorem q11EdgeS005G033082E2LogH1_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 1 5 = q11EdgeS005G033082E2LogH1 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH1 = N3.frac (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043) (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665) := by simp only [q11EdgeS005G033082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E2LogH2 = N3.frac (1374572936942107189102280579870009973181411301654741431145569140777622234208) (6857190051787027200468236551214214390689744684025829343779001166459697480065) := by simp only [q11EdgeS005G033082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6857190051787027200468236551214214390689744684025829343779001166459697480065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17341052176412458619161 : Int) * (1374572936942107189102280579870009973181411301654741431145569140777622234208 : Int) * (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) = (23836541019797593113114567993132155997748384781724649842917940206499034782807211321098323418459488 : Int) * 5432202971635468568105241 * 6857190051787027200468236551214214390689744684025829343779001166459697480065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH2) = N3.frac (23836541019797593113114567993132155997748384781724649842917940206499034782807211321098323418459488) (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 + (23836541019797593113114567993132155997748384781724649842917940206499034782807211321098323418459488 : Int) * 3) * (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) = (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043 : Int) * 3 * 37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH2)) = N3.frac (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043) (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043 : Int) * 37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 = (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043 : Int) * 37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH2)) = q11EdgeS005G033082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 1 4 q11EdgeS005G033082E2LogH2 q11EdgeS005G033082E2LogH1 q11EdgeS005G033082E2LogH2_exact hBridge32
theorem q11EdgeS005G033082E2LogH0_exact : hsum (q11EdgeS005G033082E2LogY ^ 2) 0 6 = q11EdgeS005G033082E2LogH0 := by
  have hBridge1 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge8 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E2LogH0 = N3.frac (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188) (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265) := by simp only [q11EdgeS005G033082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E2LogH1 = N3.frac (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043) (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665) := by simp only [q11EdgeS005G033082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17341052176412458619161 : Int) * (12440385933148684846805105480971587759606288043041560024959369997623171731002615785402598029891633043 : Int) * (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) = (215729381561438936298044336057528277142062080020069565308502044191302455418272742391334180643231793308379693535383100536923 : Int) * 5432202971635468568105241 * 37249648176386661761075972738935366810825618974779506125349356172250018088659425722244499119419520665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH1) = N3.frac (215729381561438936298044336057528277142062080020069565308502044191302455418272742391334180643231793308379693535383100536923) (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 + (215729381561438936298044336057528277142062080020069565308502044191302455418272742391334180643231793308379693535383100536923 : Int) * 1) * (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) = (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188 : Int) * 1 * 202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH1)) = N3.frac (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188) (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188 : Int) * 202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 = (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188 : Int) * 202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082E2LogY ^ 2) * q11EdgeS005G033082E2LogH1)) = q11EdgeS005G033082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 0 5 q11EdgeS005G033082E2LogH1 q11EdgeS005G033082E2LogH0 q11EdgeS005G033082E2LogH1_exact hBridge32
theorem q11EdgeS005G033082E2LogP0_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082E2LogP0 := by
  have hBridge1 : q11EdgeS005G033082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082E2LogP1_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082E2LogP1 := by
  have hBridge1 : q11EdgeS005G033082E2LogP1 = N3.frac (17341052176412458619161) (5432202971635468568105241) := by simp only [q11EdgeS005G033082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge10 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17341052176412458619161 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 1 * 5432202971635468568105241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogP0 * (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17341052176412458619161 : Int) * 5432202971635468568105241 = (17341052176412458619161 : Int) * 5432202971635468568105241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E2LogP0 * (q11EdgeS005G033082E2LogY ^ 2)) = q11EdgeS005G033082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 0 q11EdgeS005G033082E2LogP0 q11EdgeS005G033082E2LogP1 q11EdgeS005G033082E2LogP0_exact hBridge19
theorem q11EdgeS005G033082E2LogP2_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082E2LogP2 := by
  have hBridge1 : q11EdgeS005G033082E2LogP2 = N3.frac (300712090585059267846793750801192198836343921) (29508829125045215328680632302791747319140851668081) := by simp only [q11EdgeS005G033082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E2LogP1 = N3.frac (17341052176412458619161) (5432202971635468568105241) := by simp only [q11EdgeS005G033082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge10 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge9.trans hBridge8
  have hInt11 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29508829125045215328680632302791747319140851668081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17341052176412458619161 : Int) * (17341052176412458619161 : Int) * (29508829125045215328680632302791747319140851668081 : Int) = (300712090585059267846793750801192198836343921 : Int) * 5432202971635468568105241 * 5432202971635468568105241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogP1 * (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (300712090585059267846793750801192198836343921) (29508829125045215328680632302791747319140851668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29508829125045215328680632302791747319140851668081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29508829125045215328680632302791747319140851668081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (300712090585059267846793750801192198836343921 : Int) * 29508829125045215328680632302791747319140851668081 = (300712090585059267846793750801192198836343921 : Int) * 29508829125045215328680632302791747319140851668081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E2LogP1 * (q11EdgeS005G033082E2LogY ^ 2)) = q11EdgeS005G033082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 1 q11EdgeS005G033082E2LogP1 q11EdgeS005G033082E2LogP2 q11EdgeS005G033082E2LogP1_exact hBridge19
theorem q11EdgeS005G033082E2LogP3_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082E2LogP3 := by
  have hBridge1 : q11EdgeS005G033082E2LogP3 = N3.frac (5214664052913582423431340701187649919181830090906025860677356470281) (160297949262553882608348386911501115626513512094110296348080546748408512521) := by simp only [q11EdgeS005G033082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E2LogP2 = N3.frac (300712090585059267846793750801192198836343921) (29508829125045215328680632302791747319140851668081) := by simp only [q11EdgeS005G033082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge10 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge9.trans hBridge8
  have hInt11 : (29508829125045215328680632302791747319140851668081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (160297949262553882608348386911501115626513512094110296348080546748408512521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (300712090585059267846793750801192198836343921 : Int) * (17341052176412458619161 : Int) * (160297949262553882608348386911501115626513512094110296348080546748408512521 : Int) = (5214664052913582423431340701187649919181830090906025860677356470281 : Int) * 29508829125045215328680632302791747319140851668081 * 5432202971635468568105241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogP2 * (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (5214664052913582423431340701187649919181830090906025860677356470281) (160297949262553882608348386911501115626513512094110296348080546748408512521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160297949262553882608348386911501115626513512094110296348080546748408512521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (160297949262553882608348386911501115626513512094110296348080546748408512521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5214664052913582423431340701187649919181830090906025860677356470281 : Int) * 160297949262553882608348386911501115626513512094110296348080546748408512521 = (5214664052913582423431340701187649919181830090906025860677356470281 : Int) * 160297949262553882608348386911501115626513512094110296348080546748408512521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E2LogP2 * (q11EdgeS005G033082E2LogY ^ 2)) = q11EdgeS005G033082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 2 q11EdgeS005G033082E2LogP2 q11EdgeS005G033082E2LogP3 q11EdgeS005G033082E2LogP2_exact hBridge19
theorem q11EdgeS005G033082E2LogP4_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082E2LogP4 := by
  have hBridge1 : q11EdgeS005G033082E2LogP4 = N3.frac (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241) (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561) := by simp only [q11EdgeS005G033082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E2LogP3 = N3.frac (5214664052913582423431340701187649919181830090906025860677356470281) (160297949262553882608348386911501115626513512094110296348080546748408512521) := by simp only [q11EdgeS005G033082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge10 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge9.trans hBridge8
  have hInt11 : (160297949262553882608348386911501115626513512094110296348080546748408512521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5214664052913582423431340701187649919181830090906025860677356470281 : Int) * (17341052176412458619161 : Int) * (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 : Int) = (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241 : Int) * 160297949262553882608348386911501115626513512094110296348080546748408512521 * 5432202971635468568105241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogP3 * (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241) (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241 : Int) * 870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 = (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241 : Int) * 870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E2LogP3 * (q11EdgeS005G033082E2LogY ^ 2)) = q11EdgeS005G033082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 3 q11EdgeS005G033082E2LogP3 q11EdgeS005G033082E2LogP4 q11EdgeS005G033082E2LogP3_exact hBridge19
theorem q11EdgeS005G033082E2LogP5_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082E2LogP5 := by
  have hBridge1 : q11EdgeS005G033082E2LogP5 = N3.frac (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801) (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201) := by simp only [q11EdgeS005G033082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E2LogP4 = N3.frac (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241) (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561) := by simp only [q11EdgeS005G033082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge10 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge9.trans hBridge8
  have hInt11 : (870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (90427761424036890758452644098157713212457094435980628448987363782803153399327870193654241 : Int) * (17341052176412458619161 : Int) * (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 : Int) = (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801 : Int) * 870770996331116768440737025066021561811507976033806636696478455974675747527103458442079200194222561 * 5432202971635468568105241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogP4 * (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801) (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801 : Int) * 4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 = (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801 : Int) * 4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E2LogP4 * (q11EdgeS005G033082E2LogY ^ 2)) = q11EdgeS005G033082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 4 q11EdgeS005G033082E2LogP4 q11EdgeS005G033082E2LogP5 q11EdgeS005G033082E2LogP4_exact hBridge19
theorem q11EdgeS005G033082E2LogP6_exact : (q11EdgeS005G033082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082E2LogP6 := by
  have hBridge1 : q11EdgeS005G033082E2LogP6 = N3.frac (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961) (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441) := by simp only [q11EdgeS005G033082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E2LogP5 = N3.frac (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801) (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201) := by simp only [q11EdgeS005G033082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge10 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge9.trans hBridge8
  have hInt11 : (4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1568112529050401492801918113287866549867798554311310868254182575847296535829668930528076653850256093907531511801 : Int) * (17341052176412458619161 : Int) * (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 : Int) = (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961 : Int) * 4730204793883870207457799542100049609233290201997496842939514227699307555792029640704046488981895048259339520819602824542201 * 5432202971635468568105241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E2LogP5 * (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961) (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961 : Int) * 25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 = (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961 : Int) * 25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E2LogP5 * (q11EdgeS005G033082E2LogY ^ 2)) = q11EdgeS005G033082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2LogY ^ 2) 5 q11EdgeS005G033082E2LogP5 q11EdgeS005G033082E2LogP6 q11EdgeS005G033082E2LogP5_exact hBridge19
def q11EdgeS005G033082E2LogPositive : QI := ⟨((824312205793 : Rat) / 549755813888), ((412156102897 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082E2LogPositive_exact : logPos q11EdgeS005G033082E2LogArgument q11EdgeS005G033082E2LogK = q11EdgeS005G033082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082E2LogArgument q11EdgeS005G033082E2LogK q11EdgeS005G033082E2LogDown q11EdgeS005G033082E2LogUp q11EdgeS005G033082E2LogY q11EdgeS005G033082E2LogH0 q11EdgeS005G033082E2LogP6 q11EdgeS005G033082E2LogPositive
    q11EdgeS005G033082E2LogDown_exact q11EdgeS005G033082E2LogUp_exact q11EdgeS005G033082E2LogY_exact q11EdgeS005G033082E2LogH0_exact q11EdgeS005G033082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E2LogDown = N3.frac (1231197056645) (1099511627776) := by simp only [q11EdgeS005G033082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082E2LogUp = N3.frac (615598528323) (549755813888) := by simp only [q11EdgeS005G033082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082E2LogY = N3.frac (131685428869) (2330708684421) := by simp only [q11EdgeS005G033082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082E2LogH0 = N3.frac (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188) (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265) := by simp only [q11EdgeS005G033082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082E2LogP6 = N3.frac (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961) (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441) := by simp only [q11EdgeS005G033082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1231197056645 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2330708684421 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2330708684421 ≤ (131685428869 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (131685428869 : Int) * (202563378897704775588659469192559650449899476276579656735498832895772792342077318483619989542646519968846792528596170594842188 : Int) * (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) = (26674645423297997853142024133420110713359741331419883357654968306528805336748130638872999074544702147367962393483251671292880366154325372 : Int) * 2330708684421 * 202347649516143336652361424856502122172757414196559587170190330851581489886659045741228655362003288175538412835060787494305265 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0) = N3.frac (26674645423297997853142024133420110713359741331419883357654968306528805336748130638872999074544702147367962393483251671292880366154325372) (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (26674645423297997853142024133420110713359741331419883357654968306528805336748130638872999074544702147367962393483251671292880366154325372 : Int) * (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) = (53349290846595995706284048266840221426719482662839766715309936613057610673496261277745998149089404294735924786966503342585760732308650744 : Int) * 1 * 471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) = N3.frac (53349290846595995706284048266840221426719482662839766715309936613057610673496261277745998149089404294735924786966503342585760732308650744) (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (59888567765758477682253467760702036824179485324762764267269875002153049943083133629855744513202487419940246186651913299276841399636445952024140569489302229104661 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (131685428869 : Int) * (27192721184749109548847542533698104974881508435423924852161797422041978772363104451856700495926176350600697668064626721151535236218961 : Int) * (59888567765758477682253467760702036824179485324762764267269875002153049943083133629855744513202487419940246186651913299276841399636445952024140569489302229104661 : Int) = (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * 2330708684421 * 25695432537780298837144574671462532246476908586914582308296250313520661581355713996260627877240432971940659704284559813213036330830334545895813775441 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) = N3.frac (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109) (59888567765758477682253467760702036824179485324762764267269875002153049943083133629855744513202487419940246186651913299276841399636445952024140569489302229104661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2330708684421 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (131685428869 : Int) * (131685428869 : Int) * (5432202971635468568105241 : Int) = (17341052176412458619161 : Int) * 2330708684421 * 2330708684421 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) = N3.frac (17341052176412458619161) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082E2LogY ^ 2) = (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogY) := pow_two q11EdgeS005G033082E2LogY
  have hBridge38 : (q11EdgeS005G033082E2LogY ^ 2) = N3.frac (17341052176412458619161) (5432202971635468568105241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5432202971635468568105241 - (17341052176412458619161 : Int) * 1) * (5432202971635468568105241 : Int) = (5414861919459056109486080 : Int) * 1 * 5432202971635468568105241 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2)) = N3.frac (5414861919459056109486080) (5432202971635468568105241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59888567765758477682253467760702036824179485324762764267269875002153049943083133629855744513202487419940246186651913299276841399636445952024140569489302229104661 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5432202971635468568105241 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59697387358137596477189625169843246904105200271420454544177458612759983348150124055089694022786717332094324740500245391558894915938087912107623810891932950855680 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5414861919459056109486080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * 5432202971635468568105241 * (59697387358137596477189625169843246904105200271420454544177458612759983348150124055089694022786717332094324740500245391558894915938087912107623810891932950855680 : Int) = (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * 59888567765758477682253467760702036824179485324762764267269875002153049943083133629855744513202487419940246186651913299276841399636445952024140569489302229104661 * (5414861919459056109486080 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))) = N3.frac (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109) (59697387358137596477189625169843246904105200271420454544177458612759983348150124055089694022786717332094324740500245391558894915938087912107623810891932950855680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (59697387358137596477189625169843246904105200271420454544177458612759983348150124055089694022786717332094324740500245391558894915938087912107623810891932950855680 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * (29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 : Int) = (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * 1 * 59697387358137596477189625169843246904105200271420454544177458612759983348150124055089694022786717332094324740500245391558894915938087912107623810891932950855680 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2)))) = N3.frac (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109) (29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G033082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G033082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G033082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G033082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((615598528323 : Int) * 1099511627776 - (1231197056645 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082E2LogUp - q11EdgeS005G033082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1231197056645 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1231197056645 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1231197056645 : Int) = (1 : Int) * 1099511627776 * (1231197056645 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082E2LogUp - q11EdgeS005G033082E2LogDown) / q11EdgeS005G033082E2LogDown) = N3.frac (1) (1231197056645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((53349290846595995706284048266840221426719482662839766715309936613057610673496261277745998149089404294735924786966503342585760732308650744 : Int) * 29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 - (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * 471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565) * (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 : Int) = (51998227818368029103359115344505137807905760509732324781476640151194762786069346469213922185720788811519493267068723028424960645707891542141131503271253500325155 : Int) * 471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 * 29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) = N3.frac (51998227818368029103359115344505137807905760509732324781476640151194762786069346469213922185720788811519493267068723028424960645707891542141131503271253500325155) (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((51998227818368029103359115344505137807905760509732324781476640151194762786069346469213922185720788811519493267068723028424960645707891542141131503271253500325155 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736) * (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 : Int) = (328653332769071189987365333447612982096526709833633825612179428528492475213444199953342225914962513326187948842648113992087074616965873947266466563558285420310516050547086965887 : Int) * 459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogK : Rat) * L2.lo)) = N3.frac (328653332769071189987365333447612982096526709833633825612179428528492475213444199953342225914962513326187948842648113992087074616965873947266466563558285420310516050547086965887) (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2298349413288297464371800569038965005808050210449687499950832156591259358903779776120953219877288617285631502509259447575017454263616384616143516719339418607943680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((53349290846595995706284048266840221426719482662839766715309936613057610673496261277745998149089404294735924786966503342585760732308650744 : Int) * 29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 + (3580885151328828273105851743246753838189853910776440735980153715299496568360029534334992768137323520092178178189698574983237191119259101274585109 : Int) * 471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565) * (2298349413288297464371800569038965005808050210449687499950832156591259358903779776120953219877288617285631502509259447575017454263616384616143516719339418607943680 : Int) = (259991139091840696973108881362079747340697262548752705144885460327847154874018888468541138373152231646483759483165709337564244442120005129233089882257863787732561 : Int) * 471613423999452033370690606750307109877062046928037184117769176247264222901010220898518302138921491294685279492154908884416473217523776565 * 29848693679068798238594812584921623452052600135710227272088729306379991674075062027544847011393358666047162370250122695779447457969043956053811905445966475427840 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) = N3.frac (259991139091840696973108881362079747340697262548752705144885460327847154874018888468541138373152231646483759483165709337564244442120005129233089882257863787732561) (2298349413288297464371800569038965005808050210449687499950832156591259358903779776120953219877288617285631502509259447575017454263616384616143516719339418607943680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2298349413288297464371800569038965005808050210449687499950832156591259358903779776120953219877288617285631502509259447575017454263616384616143516719339418607943680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1231197056645 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((259991139091840696973108881362079747340697262548752705144885460327847154874018888468541138373152231646483759483165709337564244442120005129233089882257863787732561 : Int) * 1231197056645 + (1 : Int) * 2298349413288297464371800569038965005808050210449687499950832156591259358903779776120953219877288617285631502509259447575017454263616384616143516719339418607943680) * (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 : Int) = (51998227818741491393943684538343227060886310859808101925470017664111659311856034740676061034954805427314483109625653821766321111656407704755880222954828329292509 : Int) * 2298349413288297464371800569038965005808050210449687499950832156591259358903779776120953219877288617285631502509259447575017454263616384616143516719339418607943680 * 1231197056645 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogUp - q11EdgeS005G033082E2LogDown) / q11EdgeS005G033082E2LogDown)) = N3.frac (51998227818741491393943684538343227060886310859808101925470017664111659311856034740676061034954805427314483109625653821766321111656407704755880222954828329292509) (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((51998227818741491393943684538343227060886310859808101925470017664111659311856034740676061034954805427314483109625653821766321111656407704755880222954828329292509 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736) * (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 : Int) = (328653332769249270685142084469548162874424196795805076502108531234017287685676551797223185708432671200411358080751907250875952612910955630255947393459514030737328893244104524673 : Int) * 459669882657659492874360113807793001161610042089937499990166431318251871780755955224190643975457723457126300501851889515003490852723276923228703343867883721588736 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogUp - q11EdgeS005G033082E2LogDown) / q11EdgeS005G033082E2LogDown)) + ((q11EdgeS005G033082E2LogK : Rat) * L2.hi)) = N3.frac (328653332769249270685142084469548162874424196795805076502108531234017287685676551797223185708432671200411358080751907250875952612910955630255947393459514030737328893244104524673) (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1648624411586 : Int) * 219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 ≤ (328653332769071189987365333447612982096526709833633825612179428528492475213444199953342225914962513326187948842648113992087074616965873947266466563558285420310516050547086965887 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (328653332769071189987365333447612982096526709833633825612179428528492475213444199953342225914962513326187948842648113992087074616965873947266466563558285420310516050547086965887 : Int) * 1099511627776 < ((1648624411586 : Int)+1) * 219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogK : Rat) * L2.lo))) = N3.frac (1648624411586) 1099511627776 := root129_rdn_cert (1648624411586 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1648624411588 : Int)-1) * 219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 < (328653332769249270685142084469548162874424196795805076502108531234017287685676551797223185708432671200411358080751907250875952612910955630255947393459514030737328893244104524673 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (328653332769249270685142084469548162874424196795805076502108531234017287685676551797223185708432671200411358080751907250875952612910955630255947393459514030737328893244104524673 : Int) * 1099511627776 ≤ (1648624411588 : Int) * 219187680558042284428768212226768971043400784535378217692454543742299972429635980236144372928360807159960890055585808522702927996026648007978774711545888768000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogUp - q11EdgeS005G033082E2LogDown) / q11EdgeS005G033082E2LogDown)) + ((q11EdgeS005G033082E2LogK : Rat) * L2.hi))) = N3.frac (1648624411588) 1099511627776 := root129_rup_cert (1648624411588 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082E2LogPositive.lo = N3.frac (824312205793) (549755813888) := by simp only [q11EdgeS005G033082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082E2LogPositive.hi = N3.frac (412156102897) (274877906944) := by simp only [q11EdgeS005G033082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1648624411586 : Int) * 549755813888 = (824312205793 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogK : Rat) * L2.lo))) = q11EdgeS005G033082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1648624411588 : Int) * 274877906944 = (412156102897 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E2LogY * q11EdgeS005G033082E2LogP6) / ((1 : Rat) - (q11EdgeS005G033082E2LogY ^ 2))))) + ((q11EdgeS005G033082E2LogUp - q11EdgeS005G033082E2LogDown) / q11EdgeS005G033082E2LogDown)) + ((q11EdgeS005G033082E2LogK : Rat) * L2.hi))) = q11EdgeS005G033082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082E2LogValue : QI := ⟨((824312205793 : Rat) / 549755813888), ((412156102897 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082E2LogValue_exact : logI q11EdgeS005G033082E2LogArgument = q11EdgeS005G033082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082E2LogArgument q11EdgeS005G033082E2LogK q11EdgeS005G033082E2LogPositive q11EdgeS005G033082E2LogValue q11EdgeS005G033082E2LogK_exact q11EdgeS005G033082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E2LogArgument = N3.frac (175828719145030060492855221550207274584781434481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (175828719145030060492855221550207274584781434481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082E2LogPositive.lo = N3.frac (824312205793) (549755813888) := by simp only [q11EdgeS005G033082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082E2LogPositive.hi = N3.frac (412156102897) (274877906944) := by simp only [q11EdgeS005G033082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082E2LogValue.lo = N3.frac (824312205793) (549755813888) := by simp only [q11EdgeS005G033082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082E2LogValue.hi = N3.frac (412156102897) (274877906944) := by simp only [q11EdgeS005G033082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (824312205793 : Int) * 549755813888 = (824312205793 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082E2LogPositive.lo = q11EdgeS005G033082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (412156102897 : Int) * 274877906944 = (412156102897 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082E2LogPositive.hi = q11EdgeS005G033082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082E2AtanMagnitude : Rat := ((413236910755048825289191 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082E2AtanReduced : Rat := ((71161609977950000000000 : Rat) / 413236910755048825289191)
def q11EdgeS005G033082E2AtanRatio : Rat := ((-128590470843248825289191 : Rat) / 1724109252998145301156764)
def q11EdgeS005G033082E2AtanDown : Rat := ((-20501415103 : Rat) / 274877906944)
def q11EdgeS005G033082E2AtanUp : Rat := ((-82005660411 : Rat) / 1099511627776)
def q11EdgeS005G033082E2AtanIndex : Nat := 1
theorem q11EdgeS005G033082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082E2AtanArgument = q11EdgeS005G033082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082E2AtanArgument = N3.frac (-413236910755048825289191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-413236910755048825289191 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082E2AtanArgument) = N3.frac (413236910755048825289191) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-413236910755048825289191) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082E2AtanMagnitude = N3.frac (413236910755048825289191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (413236910755048825289191 : Int) * 71161609977950000000000 = (413236910755048825289191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082E2AtanArgument) = q11EdgeS005G033082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082E2AtanMagnitude = q11EdgeS005G033082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G033082E2AtanMagnitude = N3.frac (413236910755048825289191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (413236910755048825289191 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (413236910755048825289191 : Int) = (71161609977950000000000 : Int) * 1 * (413236910755048825289191 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082E2AtanMagnitude) = N3.frac (71161609977950000000000) (413236910755048825289191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082E2AtanReduced = N3.frac (71161609977950000000000) (413236910755048825289191) := by simp only [q11EdgeS005G033082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 413236910755048825289191 = (71161609977950000000000 : Int) * 413236910755048825289191 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082E2AtanMagnitude) = q11EdgeS005G033082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082E2AtanIndex_exact : atIdx q11EdgeS005G033082E2AtanReduced = q11EdgeS005G033082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G033082E2AtanReduced = N3.frac (71161609977950000000000) (413236910755048825289191) := by simp only [q11EdgeS005G033082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (413236910755048825289191 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 413236910755048825289191 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (413236910755048825289191 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (71161609977950000000000 : Int) * 8 < (3 : Int) * 413236910755048825289191 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082E2AtanIndex]
theorem q11EdgeS005G033082E2AtanRatio_exact : (q11EdgeS005G033082E2AtanReduced - (q11EdgeS005G033082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082E2AtanReduced * ((q11EdgeS005G033082E2AtanIndex : Rat) / 4)) = q11EdgeS005G033082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G033082E2AtanReduced = N3.frac (71161609977950000000000) (413236910755048825289191) := by simp only [q11EdgeS005G033082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1652947643020195301156764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 4 - (1 : Int) * 413236910755048825289191) * (1652947643020195301156764 : Int) = (-128590470843248825289191 : Int) * 413236910755048825289191 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082E2AtanReduced - ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-128590470843248825289191) (1652947643020195301156764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (413236910755048825289191 : Int) = (17790402494487500000000 : Int) * 413236910755048825289191 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082E2AtanReduced * ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (17790402494487500000000) (413236910755048825289191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 413236910755048825289191 + (17790402494487500000000 : Int) * 1) * (413236910755048825289191 : Int) = (431027313249536325289191 : Int) * 1 * 413236910755048825289191 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082E2AtanReduced * ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (431027313249536325289191) (413236910755048825289191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1652947643020195301156764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (413236910755048825289191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1724109252998145301156764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (431027313249536325289191 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-128590470843248825289191 : Int) * 413236910755048825289191 * (1724109252998145301156764 : Int) = (-128590470843248825289191 : Int) * 1652947643020195301156764 * (431027313249536325289191 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082E2AtanReduced - ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082E2AtanReduced * ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-128590470843248825289191) (1724109252998145301156764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082E2AtanRatio = N3.frac (-128590470843248825289191) (1724109252998145301156764) := by simp only [q11EdgeS005G033082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1724109252998145301156764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1724109252998145301156764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-128590470843248825289191 : Int) * 1724109252998145301156764 = (-128590470843248825289191 : Int) * 1724109252998145301156764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082E2AtanReduced - ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082E2AtanReduced * ((q11EdgeS005G033082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082E2AtanDown_exact : rdn q11EdgeS005G033082E2AtanRatio = q11EdgeS005G033082E2AtanDown := by
  have hBridge1 : q11EdgeS005G033082E2AtanRatio = N3.frac (-128590470843248825289191) (1724109252998145301156764) := by simp only [q11EdgeS005G033082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1724109252998145301156764 : Nat) := by decide +kernel
  have hInt3 : (-82005660412 : Int) * 1724109252998145301156764 ≤ (-128590470843248825289191 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-128590470843248825289191 : Int) * 1099511627776 < ((-82005660412 : Int)+1) * 1724109252998145301156764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082E2AtanRatio) = N3.frac (-82005660412) 1099511627776 := root129_rdn_cert (-82005660412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-82005660412 : Int) * 274877906944 = (-20501415103 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082E2AtanRatio) = q11EdgeS005G033082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082E2AtanUp_exact : rup q11EdgeS005G033082E2AtanRatio = q11EdgeS005G033082E2AtanUp := by
  have hBridge1 : q11EdgeS005G033082E2AtanRatio = N3.frac (-128590470843248825289191) (1724109252998145301156764) := by simp only [q11EdgeS005G033082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1724109252998145301156764 : Nat) := by decide +kernel
  have hInt3 : ((-82005660411 : Int)-1) * 1724109252998145301156764 < (-128590470843248825289191 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-128590470843248825289191 : Int) * 1099511627776 ≤ (-82005660411 : Int) * 1724109252998145301156764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082E2AtanRatio) = N3.frac (-82005660411) 1099511627776 := root129_rup_cert (-82005660411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082E2AtanUp = N3.frac (-82005660411) (1099511627776) := by simp only [q11EdgeS005G033082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-82005660411 : Int) * 1099511627776 = (-82005660411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082E2AtanRatio) = q11EdgeS005G033082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082E2AtanH0 : Rat := ((8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G033082E2AtanH1 : Rat := ((37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G033082E2AtanH2 : Rat := ((297749234588435585066119800645517892180442721489791859373569558951542853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G033082E2AtanH3 : Rat := ((562755882451339319365634309040628160224320484159 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G033082E2AtanH4 : Rat := ((827353728794027909105015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G033082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082E2AtanP1 : Rat := ((420308021225516500609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G033082E2AtanP2 : Rat := ((176658832706509229198485861624929097370881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G033082E2AtanP3 : Rat := ((74251124406882449696293726400858250576287508653323105335366529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G033082E2AtanP4 : Rat := ((31208343173226414954004907908985820016163541333308626023258679967866065986466716161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G033082E2AtanP5 : Rat := ((13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G033082E2AtanP6 : Rat := ((5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G033082E2AtanH6_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 6 0 = q11EdgeS005G033082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082E2AtanH5_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 5 1 = q11EdgeS005G033082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-420308021225516500609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH6)) = q11EdgeS005G033082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E2AtanDown ^ 2) 5 0 q11EdgeS005G033082E2AtanH6 q11EdgeS005G033082E2AtanH5 q11EdgeS005G033082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_080399d18140ded9 : q11EdgeS005G033082E2AtanH4 = N3.frac (827353728794027909105015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanH4_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 4 2 = q11EdgeS005G033082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH4 = N3.frac (827353728794027909105015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_080399d18140ded9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420308021225516500609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-420308021225516500609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH5) = N3.frac (-420308021225516500609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-420308021225516500609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827353728794027909105015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH5)) = N3.frac (827353728794027909105015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827353728794027909105015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827353728794027909105015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH5)) = q11EdgeS005G033082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E2AtanDown ^ 2) 4 1 q11EdgeS005G033082E2AtanH5 q11EdgeS005G033082E2AtanH4 q11EdgeS005G033082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d038ddd44661bb81 : q11EdgeS005G033082E2AtanH3 = N3.frac (562755882451339319365634309040628160224320484159) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanH3_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 3 3 = q11EdgeS005G033082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH3 = N3.frac (562755882451339319365634309040628160224320484159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d038ddd44661bb81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E2AtanH4 = N3.frac (827353728794027909105015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_080399d18140ded9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-420308021225516500609 : Int) * (827353728794027909105015 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-347743408602970504778133551624559111892454135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH4) = N3.frac (-347743408602970504778133551624559111892454135) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-347743408602970504778133551624559111892454135 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562755882451339319365634309040628160224320484159 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH4)) = N3.frac (562755882451339319365634309040628160224320484159) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562755882451339319365634309040628160224320484159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562755882451339319365634309040628160224320484159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH4)) = q11EdgeS005G033082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E2AtanDown ^ 2) 3 2 q11EdgeS005G033082E2AtanH4 q11EdgeS005G033082E2AtanH3 q11EdgeS005G033082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5af6bedbb240626f : q11EdgeS005G033082E2AtanH2 = N3.frac (297749234588435585066119800645517892180442721489791859373569558951542853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanH2_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 2 4 = q11EdgeS005G033082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH2 = N3.frac (297749234588435585066119800645517892180442721489791859373569558951542853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5af6bedbb240626f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E2AtanH3 = N3.frac (562755882451339319365634309040628160224320484159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d038ddd44661bb81
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-420308021225516500609 : Int) * (562755882451339319365634309040628160224320484159 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-236530811386141795429612527871154545769187173467601659381454298352831 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH3) = N3.frac (-236530811386141795429612527871154545769187173467601659381454298352831) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-236530811386141795429612527871154545769187173467601659381454298352831 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297749234588435585066119800645517892180442721489791859373569558951542853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH3)) = N3.frac (297749234588435585066119800645517892180442721489791859373569558951542853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297749234588435585066119800645517892180442721489791859373569558951542853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297749234588435585066119800645517892180442721489791859373569558951542853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH3)) = q11EdgeS005G033082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E2AtanDown ^ 2) 2 3 q11EdgeS005G033082E2AtanH3 q11EdgeS005G033082E2AtanH2 q11EdgeS005G033082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad3ea9a43c6d3e41 : q11EdgeS005G033082E2AtanH1 = N3.frac (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanH1_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 1 5 = q11EdgeS005G033082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH1 = N3.frac (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad3ea9a43c6d3e41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E2AtanH2 = N3.frac (297749234588435585066119800645517892180442721489791859373569558951542853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5af6bedbb240626f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420308021225516500609 : Int) * (297749234588435585066119800645517892180442721489791859373569558951542853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-125146391611277475688510185042153025109995149498259795453957584270468653240923388210064097477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH2) = N3.frac (-125146391611277475688510185042153025109995149498259795453957584270468653240923388210064097477) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-125146391611277475688510185042153025109995149498259795453957584270468653240923388210064097477 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH2)) = N3.frac (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH2)) = q11EdgeS005G033082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E2AtanDown ^ 2) 1 4 q11EdgeS005G033082E2AtanH2 q11EdgeS005G033082E2AtanH1 q11EdgeS005G033082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d48dd35a9d2d45c : q11EdgeS005G033082E2AtanH0 = N3.frac (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanH0_exact : hsum (-q11EdgeS005G033082E2AtanDown ^ 2) 0 6 = q11EdgeS005G033082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge8 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (-420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E2AtanH0 = N3.frac (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3d48dd35a9d2d45c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E2AtanH1 = N3.frac (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad3ea9a43c6d3e41
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420308021225516500609 : Int) * (37519278451050025398552366136763155391121140765448242116301917919798497766385538942059119411003 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-15769653683569997928920744905292437333757346756438508196455694178753924236350532130445671677197025173428461770800827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH1) = N3.frac (-15769653683569997928920744905292437333757346756438508196455694178753924236350532130445671677197025173428461770800827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-15769653683569997928920744905292437333757346756438508196455694178753924236350532130445671677197025173428461770800827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH1)) = N3.frac (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082E2AtanDown ^ 2)) * q11EdgeS005G033082E2AtanH1)) = q11EdgeS005G033082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E2AtanDown ^ 2) 0 5 q11EdgeS005G033082E2AtanH1 q11EdgeS005G033082E2AtanH0 q11EdgeS005G033082E2AtanH1_exact hBridge33
theorem q11EdgeS005G033082E2AtanP0_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb914b01848e2867 : q11EdgeS005G033082E2AtanP1 = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanP1_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP1 = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb914b01848e2867
  have hBridge2 : q11EdgeS005G033082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge10 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (420308021225516500609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E2AtanP0 * (q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420308021225516500609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (420308021225516500609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E2AtanP0 * (q11EdgeS005G033082E2AtanDown ^ 2)) = q11EdgeS005G033082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2AtanDown ^ 2) 0 q11EdgeS005G033082E2AtanP0 q11EdgeS005G033082E2AtanP1 q11EdgeS005G033082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f6f010bb885ffdad : q11EdgeS005G033082E2AtanP2 = N3.frac (176658832706509229198485861624929097370881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanP2_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP2 = N3.frac (176658832706509229198485861624929097370881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f6f010bb885ffdad
  have hBridge2 : q11EdgeS005G033082E2AtanP1 = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb914b01848e2867
  have hBridge3 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge10 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420308021225516500609 : Int) * (420308021225516500609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (176658832706509229198485861624929097370881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E2AtanP1 * (q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (176658832706509229198485861624929097370881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176658832706509229198485861624929097370881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (176658832706509229198485861624929097370881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E2AtanP1 * (q11EdgeS005G033082E2AtanDown ^ 2)) = q11EdgeS005G033082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2AtanDown ^ 2) 1 q11EdgeS005G033082E2AtanP1 q11EdgeS005G033082E2AtanP2 q11EdgeS005G033082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4feff730e09a87db : q11EdgeS005G033082E2AtanP3 = N3.frac (74251124406882449696293726400858250576287508653323105335366529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanP3_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP3 = N3.frac (74251124406882449696293726400858250576287508653323105335366529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4feff730e09a87db
  have hBridge2 : q11EdgeS005G033082E2AtanP2 = N3.frac (176658832706509229198485861624929097370881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f6f010bb885ffdad
  have hBridge3 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge10 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176658832706509229198485861624929097370881 : Int) * (420308021225516500609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (74251124406882449696293726400858250576287508653323105335366529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E2AtanP2 * (q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (74251124406882449696293726400858250576287508653323105335366529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74251124406882449696293726400858250576287508653323105335366529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (74251124406882449696293726400858250576287508653323105335366529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E2AtanP2 * (q11EdgeS005G033082E2AtanDown ^ 2)) = q11EdgeS005G033082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2AtanDown ^ 2) 2 q11EdgeS005G033082E2AtanP2 q11EdgeS005G033082E2AtanP3 q11EdgeS005G033082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e5576b4e0e28b6f : q11EdgeS005G033082E2AtanP4 = N3.frac (31208343173226414954004907908985820016163541333308626023258679967866065986466716161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanP4_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP4 = N3.frac (31208343173226414954004907908985820016163541333308626023258679967866065986466716161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7e5576b4e0e28b6f
  have hBridge2 : q11EdgeS005G033082E2AtanP3 = N3.frac (74251124406882449696293726400858250576287508653323105335366529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4feff730e09a87db
  have hBridge3 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge10 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74251124406882449696293726400858250576287508653323105335366529 : Int) * (420308021225516500609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31208343173226414954004907908985820016163541333308626023258679967866065986466716161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E2AtanP3 * (q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (31208343173226414954004907908985820016163541333308626023258679967866065986466716161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31208343173226414954004907908985820016163541333308626023258679967866065986466716161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31208343173226414954004907908985820016163541333308626023258679967866065986466716161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E2AtanP3 * (q11EdgeS005G033082E2AtanDown ^ 2)) = q11EdgeS005G033082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2AtanDown ^ 2) 3 q11EdgeS005G033082E2AtanP3 q11EdgeS005G033082E2AtanP4 q11EdgeS005G033082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d64abdb02dc393ff : q11EdgeS005G033082E2AtanP5 = N3.frac (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanP5_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP5 = N3.frac (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d64abdb02dc393ff
  have hBridge2 : q11EdgeS005G033082E2AtanP4 = N3.frac (31208343173226414954004907908985820016163541333308626023258679967866065986466716161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7e5576b4e0e28b6f
  have hBridge3 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge10 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31208343173226414954004907908985820016163541333308626023258679967866065986466716161 : Int) * (420308021225516500609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E2AtanP4 * (q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E2AtanP4 * (q11EdgeS005G033082E2AtanDown ^ 2)) = q11EdgeS005G033082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2AtanDown ^ 2) 4 q11EdgeS005G033082E2AtanP4 q11EdgeS005G033082E2AtanP5 q11EdgeS005G033082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4536e865dcd098b2 : q11EdgeS005G033082E2AtanP6 = N3.frac (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanP6_exact : (q11EdgeS005G033082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G033082E2AtanP6 = N3.frac (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4536e865dcd098b2
  have hBridge2 : q11EdgeS005G033082E2AtanP5 = N3.frac (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d64abdb02dc393ff
  have hBridge3 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501415103 : Int) * (-20501415103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420308021225516500609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E2AtanDown ^ 2) = (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanDown) := pow_two q11EdgeS005G033082E2AtanDown
  have hBridge10 : (q11EdgeS005G033082E2AtanDown ^ 2) = N3.frac (420308021225516500609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13117116964865650996473404667982812649501675666402159645001647180925299136965042022466082761880386642049 : Int) * (420308021225516500609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E2AtanP5 * (q11EdgeS005G033082E2AtanDown ^ 2)) = N3.frac (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E2AtanP5 * (q11EdgeS005G033082E2AtanDown ^ 2)) = q11EdgeS005G033082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E2AtanDown ^ 2) 5 q11EdgeS005G033082E2AtanP5 q11EdgeS005G033082E2AtanP6 q11EdgeS005G033082E2AtanP5_exact hBridge19
def q11EdgeS005G033082E2AtanSeries : QI := ⟨((-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619 : Rat) / (3465 * 2 ^ 494)), ((-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G033082E2AtanShifted : QI := ⟨((2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957 : Rat) / (330448150634765625 * 2 ^ 494)), ((2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G033082E2AtanPositive : QI := ⟨((23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861 : Rat) / (330448150634765625 * 2 ^ 494)), ((23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G033082E2AtanValue : QI := ⟨((-96225377811 : Rat) / 68719476736), ((-769803022487 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_234d96e428fb3e93 : q11EdgeS005G033082E2AtanSeries.lo = N3.frac (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8acb175f49013c71 : q11EdgeS005G033082E2AtanSeries.hi = N3.frac (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanSeries_exact : atser q11EdgeS005G033082E2AtanRatio = q11EdgeS005G033082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082E2AtanRatio q11EdgeS005G033082E2AtanDown q11EdgeS005G033082E2AtanUp q11EdgeS005G033082E2AtanH0 q11EdgeS005G033082E2AtanP6 q11EdgeS005G033082E2AtanSeries
    q11EdgeS005G033082E2AtanDown_exact q11EdgeS005G033082E2AtanUp_exact q11EdgeS005G033082E2AtanH0_exact q11EdgeS005G033082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E2AtanDown = N3.frac (-20501415103) (274877906944) := by simp only [q11EdgeS005G033082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082E2AtanUp = N3.frac (-82005660411) (1099511627776) := by simp only [q11EdgeS005G033082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082E2AtanH0 = N3.frac (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3d48dd35a9d2d45c
  have hBridge7 : q11EdgeS005G033082E2AtanP6 = N3.frac (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4536e865dcd098b2
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-20501415103 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20501415103 : Int) * (8517227313223109406480258876782058927328823689003734785831096596178210196903514140903956364146317518288756912380019013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-174615212674996366794635745407809518932175125424965343361644114163939850610306308642102441076362281671278599678563369468545353339 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanH0) = N3.frac (-174615212674996366794635745407809518932175125424965343361644114163939850610306308642102441076362281671278599678563369468545353339) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G033082E2AtanDown) = N3.frac (20501415103) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20501415103) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20501415103 : Int) * (5513229475686334617199863509681394067385265347202225454485407984775870619373928114649440858939342493085893191175798773507841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (113029006039140591811773005326920719051186878708794243727798182352200827986006614254110362375964328748640803745816387303282527766322623 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) = N3.frac (113029006039140591811773005326920719051186878708794243727798182352200827986006614254110362375964328748640803745816387303282527766322623) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (113029006039140591811773005326920719051186878708794243727798182352200827986006614254110362375964328748640803745816387303282527766322623 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8694538926087737831674846563609286080860529131445711055984475565553909845077431865700797105843409903741600288139722100252502135870971 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) / (13 : Rat)) = N3.frac (8694538926087737831674846563609286080860529131445711055984475565553909845077431865700797105843409903741600288139722100252502135870971) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-174615212674996366794635745407809518932175125424965343361644114163939850610306308642102441076362281671278599678563369468545353339 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (8694538926087737831674846563609286080860529131445711055984475565553909845077431865700797105843409903741600288139722100252502135870971 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanH0) - (((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) / (13 : Rat))) = N3.frac (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-174615212674996366794635745407809518932175125424965343361644114163939850610306308642102441076362281671278599678563369468545353339 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (8694538926087737831674846563609286080860529131445711055984475565553909845077431865700797105843409903741600288139722100252502135870971 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-13193552443768892848847986301349528360376705148544317629193582868315223241923330914836813167474126953235073467053113163103107327969983571524298921180589 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanH0) + (((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) / (13 : Rat))) = N3.frac (-13193552443768892848847986301349528360376705148544317629193582868315223241923330914836813167474126953235073467053113163103107327969983571524298921180589) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-82005660411 : Int) * 274877906944 - (-20501415103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G033082E2AtanUp - q11EdgeS005G033082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-13193552443768892848847986301349528360376705148544317629193582868315223241923330914836813167474126953235073467053113163103107327969983571524298921180589 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanH0) + (((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G033082E2AtanUp - q11EdgeS005G033082E2AtanDown)) = N3.frac (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G033082E2AtanSeries.lo = N3.frac (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_234d96e428fb3e93
  have hBridge53 : q11EdgeS005G033082E2AtanSeries.hi = N3.frac (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8acb175f49013c71
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanH0) - (((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) / (13 : Rat))) = q11EdgeS005G033082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G033082E2AtanDown * q11EdgeS005G033082E2AtanH0) + (((-q11EdgeS005G033082E2AtanDown) * q11EdgeS005G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G033082E2AtanUp - q11EdgeS005G033082E2AtanDown)) = q11EdgeS005G033082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_642e72944be36cfe : q11EdgeS005G033082E2AtanShifted.lo = N3.frac (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d98d86b2909cf4a1 : q11EdgeS005G033082E2AtanShifted.hi = N3.frac (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanShifted_exact : atanS q11EdgeS005G033082E2AtanReduced = q11EdgeS005G033082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082E2AtanReduced q11EdgeS005G033082E2AtanRatio q11EdgeS005G033082E2AtanIndex q11EdgeS005G033082E2AtanSeries q11EdgeS005G033082E2AtanShifted
    q11EdgeS005G033082E2AtanIndex_exact q11EdgeS005G033082E2AtanRatio_exact q11EdgeS005G033082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082E2AtanSeries.lo = N3.frac (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_234d96e428fb3e93
  have hBridge9 : q11EdgeS005G033082E2AtanSeries.hi = N3.frac (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8acb175f49013c71
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-13193552443768953102002744089372701867063390960896857992660463787092841214339000203432039554076956259759016961883746092393104136244138321364100507009619 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082E2AtanSeries.lo) = N3.frac (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-13193552443607709093348192517301310312739461263006054121047563215267199975353032346304786043997310825828789258754358466311701740351442938267137335066029 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082E2AtanSeries.hi) = N3.frac (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082E2AtanShifted.lo = N3.frac (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_642e72944be36cfe
  have hBridge21 : q11EdgeS005G033082E2AtanShifted.hi = N3.frac (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d98d86b2909cf4a1
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082E2AtanSeries.lo) = q11EdgeS005G033082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082E2AtanSeries.hi) = q11EdgeS005G033082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f1e70b8fd96abd72 : q11EdgeS005G033082E2AtanPositive.lo = N3.frac (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4645d81fd921fc84 : q11EdgeS005G033082E2AtanPositive.hi = N3.frac (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E2AtanPositive_exact : atanP q11EdgeS005G033082E2AtanMagnitude = q11EdgeS005G033082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082E2AtanMagnitude q11EdgeS005G033082E2AtanReduced q11EdgeS005G033082E2AtanShifted q11EdgeS005G033082E2AtanPositive
    q11EdgeS005G033082E2AtanReduced_exact q11EdgeS005G033082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E2AtanMagnitude = N3.frac (413236910755048825289191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (413236910755048825289191 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082E2AtanShifted.lo = N3.frac (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_642e72944be36cfe
  have hBridge24 : q11EdgeS005G033082E2AtanShifted.hi = N3.frac (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d98d86b2909cf4a1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (2882232898822585640779648501206750400466845447429948864426737592674886095506481563567702493511758499364494514177664799946041298350378487877374984702067374122854274019 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082E2AtanShifted.hi) = N3.frac (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (2882232898807208213773022524755577985097211258324875189050431169165885141048034536306072149338175554439550419251397945125990406029899786568559030684051593414869756957 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082E2AtanShifted.lo) = N3.frac (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082E2AtanPositive.lo = N3.frac (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1e70b8fd96abd72
  have hBridge46 : q11EdgeS005G033082E2AtanPositive.hi = N3.frac (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4645d81fd921fc84
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082E2AtanShifted.hi) = q11EdgeS005G033082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082E2AtanShifted.lo) = q11EdgeS005G033082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082E2AtanValue_exact : atanI q11EdgeS005G033082E2AtanArgument = q11EdgeS005G033082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082E2AtanArgument q11EdgeS005G033082E2AtanMagnitude q11EdgeS005G033082E2AtanPositive q11EdgeS005G033082E2AtanValue
    q11EdgeS005G033082E2AtanMagnitude_exact q11EdgeS005G033082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E2AtanArgument = N3.frac (-413236910755048825289191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-413236910755048825289191 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082E2AtanPositive.lo = N3.frac (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1e70b8fd96abd72
  have hBridge10 : q11EdgeS005G033082E2AtanPositive.hi = N3.frac (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4645d81fd921fc84
  have hBridge11 : (-q11EdgeS005G033082E2AtanPositive.hi) = N3.frac (-23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-1539606044976 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (-23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7366924123273882039608124234520924534216546409855193539832125564064304914998799802203056077238925174511980736781574957788838195349614064988391468709112621713925865472 rfl
  have hInt14 : (-23666332656797965963248560665382646598534089758297821925657421211791422675542035136441859790861387162673847340236899561799771363341631620973863231424239573959576671203 : Int) * 1099511627776 < ((-1539606044976 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9534417637421294650606304517406139918000473221916876831616278912657434264705087500479538683878261825595519757492915586481048110476532667177695187290887378286074134527 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082E2AtanPositive.hi)) = N3.frac (-1539606044976) 1099511627776 := root129_rdn_cert (-1539606044976 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082E2AtanPositive.lo) = N3.frac (-23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-1539606044974 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (-23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7373242254556764809329919589337941304147401954924813360035480419111582037790164777821443137935767018879853238549033369202134957534713002255993218329411884370953764863 rfl
  have hInt19 : (-23666332656782588536157427980127998299713383425433112928020029690123561369226346086796620750789284781235490271505046771979182968549780466943697845877093059590761720861 : Int) * 1099511627776 ≤ (-1539606044974 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9528099506138411880884509162589123148069617676847257011412924057610157141913722524861151623181419981227647255725457175067751348291433729910093437670588115629046235136 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082E2AtanPositive.lo)) = N3.frac (-1539606044974) 1099511627776 := root129_rup_cert (-1539606044974 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082E2AtanValue.lo = N3.frac (-96225377811) (68719476736) := by simp only [q11EdgeS005G033082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082E2AtanValue.hi = N3.frac (-769803022487) (549755813888) := by simp only [q11EdgeS005G033082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1539606044976 : Int) * 68719476736 = (-96225377811 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082E2AtanPositive.hi)) = q11EdgeS005G033082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1539606044974 : Int) * 549755813888 = (-769803022487 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082E2AtanPositive.lo)) = q11EdgeS005G033082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082E2 : EV := ⟨⟨((21004928193 : Rat) / 1099511627776), ((21004928197 : Rat) / 1099511627776)⟩, ⟨((824312205793 : Rat) / 1099511627776), ((412156102897 : Rat) / 549755813888)⟩, ⟨((-96225377811 : Rat) / 68719476736), ((-769803022487 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G033082E2AtU_exact : edge q11EdgeS005G033082E2U q11EdgeS005G033082Y = q11EdgeS005G033082E2 := by
  refine q11Edge082_exact q11EdgeS005G033082E2U q11EdgeS005G033082Y q11EdgeS005G033082E2LogArgument q11EdgeS005G033082E2AtanArgument q11EdgeS005G033082E2LogValue q11EdgeS005G033082E2AtanValue q11EdgeS005G033082E2
    q11EdgeS005G033082E2LogArgument_exact q11EdgeS005G033082E2AtanArgument_exact q11EdgeS005G033082E2LogValue_exact q11EdgeS005G033082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E2U = N3.frac (-413236910755048825289191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-413236910755048825289191 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082E2LogValue.lo = N3.frac (824312205793) (549755813888) := by simp only [q11EdgeS005G033082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082E2LogValue.hi = N3.frac (412156102897) (274877906944) := by simp only [q11EdgeS005G033082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (824312205793 : Int) * (1099511627776 : Int) = (824312205793 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) = N3.frac (824312205793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (412156102897 : Int) * (549755813888 : Int) = (412156102897 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) = N3.frac (412156102897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082E2AtanValue.lo = N3.frac (-96225377811) (68719476736) := by simp only [q11EdgeS005G033082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082E2AtanValue.hi = N3.frac (-769803022487) (549755813888) := by simp only [q11EdgeS005G033082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((412156102897 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137599710991 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) - (1 : Rat)) = N3.frac (-137599710991) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-413236910755048825289191 : Int) * (-137599710991 : Int) * (108923320049127984165211382743040000 : Int) = (56861279490708377953886733596198281 : Int) * 198130364968397742205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) - (1 : Rat))) = N3.frac (56861279490708377953886733596198281) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (21274085947095309407267848192 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-96225377811 : Int) * (21274085947095309407267848192 : Int) = (-10699301259011353326980390625 : Int) * 39626072993679548441 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.lo) = N3.frac (-10699301259011353326980390625) (21274085947095309407267848192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (21274085947095309407267848192 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((56861279490708377953886733596198281 : Int) * 21274085947095309407267848192 + (-10699301259011353326980390625 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (2080857044570248919747133596198281 : Int) * 108923320049127984165211382743040000 * 21274085947095309407267848192 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.lo)) = N3.frac (2080857044570248919747133596198281) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((824312205793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275199421983 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) - (1 : Rat)) = N3.frac (-275199421983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-413236910755048825289191 : Int) * (-275199421983 : Int) * (217846640098255968330422765486080000 : Int) = (113722558981829992818528516017685753 : Int) * 198130364968397742205000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) - (1 : Rat))) = N3.frac (113722558981829992818528516017685753) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-769803022487 : Int) * (170192687576762475258142785536 : Int) = (-85594410071979636600252578125 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.hi) = N3.frac (-85594410071979636600252578125) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((113722558981829992818528516017685753 : Int) * 170192687576762475258142785536 + (-85594410071979636600252578125 : Int) * 217846640098255968330422765486080000) * (217846640098255968330422765486080000 : Int) = (4161714089696057970205216017685753 : Int) * 217846640098255968330422765486080000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.hi)) = N3.frac (4161714089696057970205216017685753) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt79 : (21004928193 : Int) * 108923320049127984165211382743040000 ≤ (2080857044570248919747133596198281 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2080857044570248919747133596198281 : Int) * 1099511627776 < ((21004928193 : Int)+1) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.lo))) = N3.frac (21004928193) 1099511627776 := root129_rdn_cert (21004928193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (217846640098255968330422765486080000 : Nat) := by decide +kernel
  have hInt83 : ((21004928197 : Int)-1) * 217846640098255968330422765486080000 < (4161714089696057970205216017685753 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4161714089696057970205216017685753 : Int) * 1099511627776 ≤ (21004928197 : Int) * 217846640098255968330422765486080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.hi))) = N3.frac (21004928197) 1099511627776 := root129_rup_cert (21004928197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082E2.g.lo = N3.frac (21004928193) (1099511627776) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (21004928193 : Int) * 1099511627776 = (21004928193 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.lo))) = q11EdgeS005G033082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082E2.g.hi = N3.frac (21004928197) (1099511627776) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (21004928197 : Int) * 1099511627776 = (21004928197 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E2AtanValue.hi))) = q11EdgeS005G033082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082E2.l.lo = N3.frac (824312205793) (1099511627776) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (824312205793 : Int) * 1099511627776 = (824312205793 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.lo) = q11EdgeS005G033082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082E2.l.hi = N3.frac (412156102897) (549755813888) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (412156102897 : Int) * 549755813888 = (412156102897 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E2LogValue.hi) = q11EdgeS005G033082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082E2.a.lo = N3.frac (-96225377811) (68719476736) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-96225377811 : Int) * 68719476736 = (-96225377811 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082E2AtanValue.lo = q11EdgeS005G033082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082E2.a.hi = N3.frac (-769803022487) (549755813888) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-769803022487 : Int) * 549755813888 = (-769803022487 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082E2AtanValue.hi = q11EdgeS005G033082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082E2_exact : edge (q11EdgeS005G033082X - 2) q11EdgeS005G033082Y = q11EdgeS005G033082E2 := by
  rw [q11EdgeS005G033082E2U_exact]
  exact q11EdgeS005G033082E2AtU_exact

end Li2Lean.P0.Q11Data
end
