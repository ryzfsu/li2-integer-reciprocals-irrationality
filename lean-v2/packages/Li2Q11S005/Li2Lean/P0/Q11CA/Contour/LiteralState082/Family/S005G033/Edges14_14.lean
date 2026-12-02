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

def q11EdgeS005G033082E0U : Rat := ((-16976180818253340879191 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082E0LogArgument : Rat := ((5352165449827905669757741700717545268856814481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082E0AtanArgument : Rat := ((-16976180818253340879191 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082E0U_exact : q11EdgeS005G033082X = q11EdgeS005G033082E0U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0U = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16976180818253340879191 : Int) * 198130364968397742205000 = (-16976180818253340879191 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082X = q11EdgeS005G033082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G033082E0LogArgument_exact : q11EdgeS005G033082E0U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082E0LogArgument := by
  have hBridge1 : q11EdgeS005G033082E0U = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16976180818253340879191 : Int) * (-16976180818253340879191 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (288190715174032670271539200717545268856814481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0U * q11EdgeS005G033082E0U) = N3.frac (288190715174032670271539200717545268856814481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0U ^ 2) = (q11EdgeS005G033082E0U * q11EdgeS005G033082E0U) := pow_two q11EdgeS005G033082E0U
  have hBridge8 : (q11EdgeS005G033082E0U ^ 2) = N3.frac (288190715174032670271539200717545268856814481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((288190715174032670271539200717545268856814481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (5352165449827905669757741700717545268856814481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082E0U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (5352165449827905669757741700717545268856814481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082E0LogArgument = N3.frac (5352165449827905669757741700717545268856814481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5352165449827905669757741700717545268856814481 : Int) * 39255641522510491257503812347741638262025000000 = (5352165449827905669757741700717545268856814481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082E0U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082E0AtanArgument_exact : q11EdgeS005G033082E0U / q11EdgeS005G033082Y = q11EdgeS005G033082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G033082E0U = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16976180818253340879191 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-16976180818253340879191 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0U / q11EdgeS005G033082Y) = N3.frac (-16976180818253340879191) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082E0AtanArgument = N3.frac (-16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-16976180818253340879191 : Int) * 71161609977950000000000 = (-16976180818253340879191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082E0U / q11EdgeS005G033082Y) = q11EdgeS005G033082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082E0LogK : Int := -3
def q11EdgeS005G033082E0LogDown : Rat := ((1199270814105 : Rat) / 1099511627776)
def q11EdgeS005G033082E0LogUp : Rat := ((599635407053 : Rat) / 549755813888)
def q11EdgeS005G033082E0LogY : Rat := ((99759186329 : Rat) / 2298782441881)
theorem q11EdgeS005G033082E0LogK_exact : logRed q11EdgeS005G033082E0LogArgument = q11EdgeS005G033082E0LogK := by
  have hBridge1 : q11EdgeS005G033082E0LogArgument = N3.frac (5352165449827905669757741700717545268856814481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (14330060775137293960702277574417104020376823921 : Int) * 5352165449827905669757741700717545268856814481 + (-1953779207267403635914360483937156830717072652 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082E0LogArgument.num = (5352165449827905669757741700717545268856814481 : Int) ∧ q11EdgeS005G033082E0LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (14330060775137293960702277574417104020376823921) (-1953779207267403635914360483937156830717072652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 5352165449827905669757741700717545268856814481 := by decide +kernel
  have hInt6 : (5352165449827905669757741700717545268856814481 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5352165449827905669757741700717545268856814481 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4906955190313811407187976543467704782753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5352165449827905669757741700717545268856814481 : Int) * 8 * (4906955190313811407187976543467704782753125000 : Int) = (5352165449827905669757741700717545268856814481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082E0LogArgument / pow2z (-3 : Int)) = N3.frac (5352165449827905669757741700717545268856814481) (4906955190313811407187976543467704782753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (5352165449827905669757741700717545268856814481 : Int) * 3 ≤ (4 : Int) * 4906955190313811407187976543467704782753125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082E0LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (4906955190313811407187976543467704782753125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 4906955190313811407187976543467704782753125000 ≤ (5352165449827905669757741700717545268856814481 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082E0LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (151 : Int) - 154 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082E0LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5352165449827905669757741700717545268856814481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G033082E0LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS005G033082E0LogDown_exact : rdn (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK) = q11EdgeS005G033082E0LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G033082E0LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G033082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G033082E0LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082E0LogArgument = N3.frac (5352165449827905669757741700717545268856814481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4906955190313811407187976543467704782753125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5352165449827905669757741700717545268856814481 : Int) * 8 * (4906955190313811407187976543467704782753125000 : Int) = (5352165449827905669757741700717545268856814481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK) = N3.frac (5352165449827905669757741700717545268856814481) (4906955190313811407187976543467704782753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4906955190313811407187976543467704782753125000 : Nat) := by decide +kernel
  have hInt18 : (1199270814105 : Int) * 4906955190313811407187976543467704782753125000 ≤ (5352165449827905669757741700717545268856814481 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (5352165449827905669757741700717545268856814481 : Int) * 1099511627776 < ((1199270814105 : Int)+1) * 4906955190313811407187976543467704782753125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK)) = N3.frac (1199270814105) 1099511627776 := root129_rdn_cert (1199270814105 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082E0LogDown = N3.frac (1199270814105) (1099511627776) := by simp only [q11EdgeS005G033082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1199270814105 : Int) * 1099511627776 = (1199270814105 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK)) = q11EdgeS005G033082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G033082E0LogUp_exact : rup (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK) = q11EdgeS005G033082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G033082E0LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G033082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G033082E0LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G033082E0LogArgument = N3.frac (5352165449827905669757741700717545268856814481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4906955190313811407187976543467704782753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5352165449827905669757741700717545268856814481 : Int) * 8 * (4906955190313811407187976543467704782753125000 : Int) = (5352165449827905669757741700717545268856814481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK) = N3.frac (5352165449827905669757741700717545268856814481) (4906955190313811407187976543467704782753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4906955190313811407187976543467704782753125000 : Nat) := by decide +kernel
  have hInt25 : ((1199270814106 : Int)-1) * 4906955190313811407187976543467704782753125000 < (5352165449827905669757741700717545268856814481 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (5352165449827905669757741700717545268856814481 : Int) * 1099511627776 ≤ (1199270814106 : Int) * 4906955190313811407187976543467704782753125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK)) = N3.frac (1199270814106) 1099511627776 := root129_rup_cert (1199270814106 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G033082E0LogUp = N3.frac (599635407053) (549755813888) := by simp only [q11EdgeS005G033082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1199270814106 : Int) * 549755813888 = (599635407053 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G033082E0LogArgument / pow2z q11EdgeS005G033082E0LogK)) = q11EdgeS005G033082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G033082E0LogY_exact : logCoordinate q11EdgeS005G033082E0LogDown = q11EdgeS005G033082E0LogY := by
  have hBridge1 : q11EdgeS005G033082E0LogDown = N3.frac (1199270814105) (1099511627776) := by simp only [q11EdgeS005G033082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1199270814105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99759186329 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082E0LogDown - (1 : Rat)) = N3.frac (99759186329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1199270814105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298782441881 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082E0LogDown + (1 : Rat)) = N3.frac (2298782441881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99759186329 : Int) * 1099511627776 * (2298782441881 : Int) = (99759186329 : Int) * 1099511627776 * (2298782441881 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082E0LogDown - (1 : Rat)) / (q11EdgeS005G033082E0LogDown + (1 : Rat))) = N3.frac (99759186329) (2298782441881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082E0LogDown = ((q11EdgeS005G033082E0LogDown - (1 : Rat)) / (q11EdgeS005G033082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082E0LogDown = N3.frac (99759186329) (2298782441881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99759186329 : Int) * 2298782441881 = (99759186329 : Int) * 2298782441881 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082E0LogDown = q11EdgeS005G033082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082E0LogH0 : Rat := ((1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508 : Rat) / 1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315)
def q11EdgeS005G033082E0LogH1 : Rat := ((81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673 : Rat) / 245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915)
def q11EdgeS005G033082E0LogH2 : Rat := ((9309201850335910987958706312759180292032681336857183775420955694743649442848 : Rat) / 46483388763485826267732794951318683114820416453124857942676870256253476793515)
def q11EdgeS005G033082E0LogH3 : Rat := ((251692714107016138123194576577992263554308491408269 : Rat) / 1759268127818460107542695685397873771543386019581023)
def q11EdgeS005G033082E0LogH4 : Rat := ((5292543174856120166860540 : Rat) / 47559606435903358285363449)
def q11EdgeS005G033082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082E0LogP1 : Rat := ((9951895257024140496241 : Rat) / 5284400715100373142818161)
def q11EdgeS005G033082E0LogP2 : Rat := ((99040219206779583429085451221432761735130081 : Rat) / 27924890917753335040360248974569424945133111421921)
def q11EdgeS005G033082E0LogP3 : Rat := ((985637887778580918611820376393766941481530929825226973358026525521 : Rat) / 147566313534875638945183476035932327348636242708332882357704350019852307281)
def q11EdgeS005G033082E0LogP4 : Rat := ((9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561 : Rat) / 779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241)
def q11EdgeS005G033082E0LogP5 : Rat := ((97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201 : Rat) / 4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801)
def q11EdgeS005G033082E0LogP6 : Rat := ((971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441 : Rat) / 21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961)
theorem q11EdgeS005G033082E0LogH6_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 6 0 = q11EdgeS005G033082E0LogH6 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082E0LogH5_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 5 1 = q11EdgeS005G033082E0LogH5 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9951895257024140496241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5284400715100373142818161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH6)) = q11EdgeS005G033082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 5 0 q11EdgeS005G033082E0LogH6 q11EdgeS005G033082E0LogH5 q11EdgeS005G033082E0LogH6_exact hBridge32
theorem q11EdgeS005G033082E0LogH4_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 4 2 = q11EdgeS005G033082E0LogH4 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH4 = N3.frac (5292543174856120166860540) (47559606435903358285363449) := by simp only [q11EdgeS005G033082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9951895257024140496241 : Int) * (1 : Int) * (5284400715100373142818161 : Int) = (904717750638558226931 : Int) * 5284400715100373142818161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH5) = N3.frac (904717750638558226931) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47559606435903358285363449 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5284400715100373142818161 + (904717750638558226931 : Int) * 9) * (47559606435903358285363449 : Int) = (5292543174856120166860540 : Int) * 9 * 5284400715100373142818161 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH5)) = N3.frac (5292543174856120166860540) (47559606435903358285363449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47559606435903358285363449 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47559606435903358285363449 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5292543174856120166860540 : Int) * 47559606435903358285363449 = (5292543174856120166860540 : Int) * 47559606435903358285363449 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH5)) = q11EdgeS005G033082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 4 1 q11EdgeS005G033082E0LogH5 q11EdgeS005G033082E0LogH4 q11EdgeS005G033082E0LogH5_exact hBridge32
theorem q11EdgeS005G033082E0LogH3_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 3 3 = q11EdgeS005G033082E0LogH3 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH3 = N3.frac (251692714107016138123194576577992263554308491408269) (1759268127818460107542695685397873771543386019581023) := by simp only [q11EdgeS005G033082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E0LogH4 = N3.frac (5292543174856120166860540) (47559606435903358285363449) := by simp only [q11EdgeS005G033082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47559606435903358285363449 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (251324018259780015363242240771124824506198002797289 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9951895257024140496241 : Int) * (5292543174856120166860540 : Int) * (251324018259780015363242240771124824506198002797289 : Int) = (52670835319446108564619400981062721158641230140 : Int) * 5284400715100373142818161 * 47559606435903358285363449 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH4) = N3.frac (52670835319446108564619400981062721158641230140) (251324018259780015363242240771124824506198002797289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (251324018259780015363242240771124824506198002797289 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1759268127818460107542695685397873771543386019581023 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 251324018259780015363242240771124824506198002797289 + (52670835319446108564619400981062721158641230140 : Int) * 7) * (1759268127818460107542695685397873771543386019581023 : Int) = (251692714107016138123194576577992263554308491408269 : Int) * 7 * 251324018259780015363242240771124824506198002797289 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH4)) = N3.frac (251692714107016138123194576577992263554308491408269) (1759268127818460107542695685397873771543386019581023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1759268127818460107542695685397873771543386019581023 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1759268127818460107542695685397873771543386019581023 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (251692714107016138123194576577992263554308491408269 : Int) * 1759268127818460107542695685397873771543386019581023 = (251692714107016138123194576577992263554308491408269 : Int) * 1759268127818460107542695685397873771543386019581023 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH4)) = q11EdgeS005G033082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 3 2 q11EdgeS005G033082E0LogH4 q11EdgeS005G033082E0LogH3 q11EdgeS005G033082E0LogH4_exact hBridge32
theorem q11EdgeS005G033082E0LogH2_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 2 4 = q11EdgeS005G033082E0LogH2 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH2 = N3.frac (9309201850335910987958706312759180292032681336857183775420955694743649442848) (46483388763485826267732794951318683114820416453124857942676870256253476793515) := by simp only [q11EdgeS005G033082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E0LogH3 = N3.frac (251692714107016138123194576577992263554308491408269) (1759268127818460107542695685397873771543386019581023) := by simp only [q11EdgeS005G033082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1759268127818460107542695685397873771543386019581023 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9296677752697165253546558990263736622964083290624971588535374051250695358703 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9951895257024140496241 : Int) * (251692714107016138123194576577992263554308491408269 : Int) * (9296677752697165253546558990263736622964083290624971588535374051250695358703 : Int) = (2504819527749146882429464499088733813719609246442437377116328698590816829 : Int) * 5284400715100373142818161 * 1759268127818460107542695685397873771543386019581023 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH3) = N3.frac (2504819527749146882429464499088733813719609246442437377116328698590816829) (9296677752697165253546558990263736622964083290624971588535374051250695358703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9296677752697165253546558990263736622964083290624971588535374051250695358703 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46483388763485826267732794951318683114820416453124857942676870256253476793515 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9296677752697165253546558990263736622964083290624971588535374051250695358703 + (2504819527749146882429464499088733813719609246442437377116328698590816829 : Int) * 5) * (46483388763485826267732794951318683114820416453124857942676870256253476793515 : Int) = (9309201850335910987958706312759180292032681336857183775420955694743649442848 : Int) * 5 * 9296677752697165253546558990263736622964083290624971588535374051250695358703 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH3)) = N3.frac (9309201850335910987958706312759180292032681336857183775420955694743649442848) (46483388763485826267732794951318683114820416453124857942676870256253476793515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46483388763485826267732794951318683114820416453124857942676870256253476793515 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46483388763485826267732794951318683114820416453124857942676870256253476793515 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9309201850335910987958706312759180292032681336857183775420955694743649442848 : Int) * 46483388763485826267732794951318683114820416453124857942676870256253476793515 = (9309201850335910987958706312759180292032681336857183775420955694743649442848 : Int) * 46483388763485826267732794951318683114820416453124857942676870256253476793515 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH3)) = q11EdgeS005G033082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 2 3 q11EdgeS005G033082E0LogH3 q11EdgeS005G033082E0LogH2 q11EdgeS005G033082E0LogH3_exact hBridge32
theorem q11EdgeS005G033082E0LogH1_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 1 5 = q11EdgeS005G033082E0LogH1 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH1 = N3.frac (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673) (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915) := by simp only [q11EdgeS005G033082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E0LogH2 = N3.frac (9309201850335910987958706312759180292032681336857183775420955694743649442848) (46483388763485826267732794951318683114820416453124857942676870256253476793515) := by simp only [q11EdgeS005G033082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46483388763485826267732794951318683114820416453124857942676870256253476793515 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9951895257024140496241 : Int) * (9309201850335910987958706312759180292032681336857183775420955694743649442848 : Int) * (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) = (92644201741038305170115177769596172677494302247439482727050713856610860490291290384769693888334368 : Int) * 5284400715100373142818161 * 46483388763485826267732794951318683114820416453124857942676870256253476793515 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH2) = N3.frac (92644201741038305170115177769596172677494302247439482727050713856610860490291290384769693888334368) (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 + (92644201741038305170115177769596172677494302247439482727050713856610860490291290384769693888334368 : Int) * 3) * (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) = (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673 : Int) * 3 * 245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH2)) = N3.frac (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673) (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673 : Int) * 245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 = (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673 : Int) * 245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH2)) = q11EdgeS005G033082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 1 4 q11EdgeS005G033082E0LogH2 q11EdgeS005G033082E0LogH1 q11EdgeS005G033082E0LogH2_exact hBridge32
theorem q11EdgeS005G033082E0LogH0_exact : hsum (q11EdgeS005G033082E0LogY ^ 2) 0 6 = q11EdgeS005G033082E0LogH0 := by
  have hBridge1 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge8 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082E0LogH0 = N3.frac (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508) (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315) := by simp only [q11EdgeS005G033082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082E0LogH1 = N3.frac (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673) (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915) := by simp only [q11EdgeS005G033082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9951895257024140496241 : Int) * (81971595142425421652037590564028809571196014408645266268596486264464386275980801564765031894218009673 : Int) * (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) = (815772728908606628199542496670880118247943454157969647381653542590448270998362342764216985756284313359199435933145558139193 : Int) * 5284400715100373142818161 * 245636852822053150040602426158777640195555560319193480357608306651823326246471530823140786600989025915 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH1) = N3.frac (815772728908606628199542496670880118247943454157969647381653542590448270998362342764216985756284313359199435933145558139193) (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 + (815772728908606628199542496670880118247943454157969647381653542590448270998362342764216985756284313359199435933145558139193 : Int) * 1) * (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) = (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508 : Int) * 1 * 1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH1)) = N3.frac (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508) (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508 : Int) * 1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 = (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508 : Int) * 1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082E0LogY ^ 2) * q11EdgeS005G033082E0LogH1)) = q11EdgeS005G033082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 0 5 q11EdgeS005G033082E0LogH1 q11EdgeS005G033082E0LogH0 q11EdgeS005G033082E0LogH1_exact hBridge32
theorem q11EdgeS005G033082E0LogP0_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082E0LogP0 := by
  have hBridge1 : q11EdgeS005G033082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082E0LogP1_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082E0LogP1 := by
  have hBridge1 : q11EdgeS005G033082E0LogP1 = N3.frac (9951895257024140496241) (5284400715100373142818161) := by simp only [q11EdgeS005G033082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge10 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9951895257024140496241 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 1 * 5284400715100373142818161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E0LogP0 * (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9951895257024140496241 : Int) * 5284400715100373142818161 = (9951895257024140496241 : Int) * 5284400715100373142818161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E0LogP0 * (q11EdgeS005G033082E0LogY ^ 2)) = q11EdgeS005G033082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 0 q11EdgeS005G033082E0LogP0 q11EdgeS005G033082E0LogP1 q11EdgeS005G033082E0LogP0_exact hBridge19
theorem q11EdgeS005G033082E0LogP2_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082E0LogP2 := by
  have hBridge1 : q11EdgeS005G033082E0LogP2 = N3.frac (99040219206779583429085451221432761735130081) (27924890917753335040360248974569424945133111421921) := by simp only [q11EdgeS005G033082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0LogP1 = N3.frac (9951895257024140496241) (5284400715100373142818161) := by simp only [q11EdgeS005G033082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge10 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge9.trans hBridge8
  have hInt11 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27924890917753335040360248974569424945133111421921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9951895257024140496241 : Int) * (9951895257024140496241 : Int) * (27924890917753335040360248974569424945133111421921 : Int) = (99040219206779583429085451221432761735130081 : Int) * 5284400715100373142818161 * 5284400715100373142818161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E0LogP1 * (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (99040219206779583429085451221432761735130081) (27924890917753335040360248974569424945133111421921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27924890917753335040360248974569424945133111421921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27924890917753335040360248974569424945133111421921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99040219206779583429085451221432761735130081 : Int) * 27924890917753335040360248974569424945133111421921 = (99040219206779583429085451221432761735130081 : Int) * 27924890917753335040360248974569424945133111421921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E0LogP1 * (q11EdgeS005G033082E0LogY ^ 2)) = q11EdgeS005G033082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 1 q11EdgeS005G033082E0LogP1 q11EdgeS005G033082E0LogP2 q11EdgeS005G033082E0LogP1_exact hBridge19
theorem q11EdgeS005G033082E0LogP3_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082E0LogP3 := by
  have hBridge1 : q11EdgeS005G033082E0LogP3 = N3.frac (985637887778580918611820376393766941481530929825226973358026525521) (147566313534875638945183476035932327348636242708332882357704350019852307281) := by simp only [q11EdgeS005G033082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0LogP2 = N3.frac (99040219206779583429085451221432761735130081) (27924890917753335040360248974569424945133111421921) := by simp only [q11EdgeS005G033082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge10 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge9.trans hBridge8
  have hInt11 : (27924890917753335040360248974569424945133111421921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (147566313534875638945183476035932327348636242708332882357704350019852307281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99040219206779583429085451221432761735130081 : Int) * (9951895257024140496241 : Int) * (147566313534875638945183476035932327348636242708332882357704350019852307281 : Int) = (985637887778580918611820376393766941481530929825226973358026525521 : Int) * 27924890917753335040360248974569424945133111421921 * 5284400715100373142818161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E0LogP2 * (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (985637887778580918611820376393766941481530929825226973358026525521) (147566313534875638945183476035932327348636242708332882357704350019852307281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147566313534875638945183476035932327348636242708332882357704350019852307281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (147566313534875638945183476035932327348636242708332882357704350019852307281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (985637887778580918611820376393766941481530929825226973358026525521 : Int) * 147566313534875638945183476035932327348636242708332882357704350019852307281 = (985637887778580918611820376393766941481530929825226973358026525521 : Int) * 147566313534875638945183476035932327348636242708332882357704350019852307281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E0LogP2 * (q11EdgeS005G033082E0LogY ^ 2)) = q11EdgeS005G033082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 2 q11EdgeS005G033082E0LogP2 q11EdgeS005G033082E0LogP3 q11EdgeS005G033082E0LogP2_exact hBridge19
theorem q11EdgeS005G033082E0LogP4_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082E0LogP4 := by
  have hBridge1 : q11EdgeS005G033082E0LogP4 = N3.frac (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561) (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241) := by simp only [q11EdgeS005G033082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0LogP3 = N3.frac (985637887778580918611820376393766941481530929825226973358026525521) (147566313534875638945183476035932327348636242708332882357704350019852307281) := by simp only [q11EdgeS005G033082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge10 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge9.trans hBridge8
  have hInt11 : (147566313534875638945183476035932327348636242708332882357704350019852307281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (985637887778580918611820376393766941481530929825226973358026525521 : Int) * (9951895257024140496241 : Int) * (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 : Int) = (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561 : Int) * 147566313534875638945183476035932327348636242708332882357704350019852307281 * 5284400715100373142818161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E0LogP3 * (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561) (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561 : Int) * 779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 = (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561 : Int) * 779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E0LogP3 * (q11EdgeS005G033082E0LogY ^ 2)) = q11EdgeS005G033082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 3 q11EdgeS005G033082E0LogP3 q11EdgeS005G033082E0LogP4 q11EdgeS005G033082E0LogP3_exact hBridge19
theorem q11EdgeS005G033082E0LogP5_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082E0LogP5 := by
  have hBridge1 : q11EdgeS005G033082E0LogP5 = N3.frac (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201) (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801) := by simp only [q11EdgeS005G033082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0LogP4 = N3.frac (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561) (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241) := by simp only [q11EdgeS005G033082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge10 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge9.trans hBridge8
  have hInt11 : (779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9808965020526951497848584240475146966027945149613141119492580668749950600383517991066561 : Int) * (9951895257024140496241 : Int) * (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 : Int) = (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201 : Int) * 779799532768422698541595003678659175223985905775217397960661290958169289671338193089335830479330241 * 5284400715100373142818161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E0LogP4 * (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201) (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201 : Int) * 4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 = (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201 : Int) * 4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E0LogP4 * (q11EdgeS005G033082E0LogY ^ 2)) = q11EdgeS005G033082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 4 q11EdgeS005G033082E0LogP4 q11EdgeS005G033082E0LogP5 q11EdgeS005G033082E0LogP4_exact hBridge19
theorem q11EdgeS005G033082E0LogP6_exact : (q11EdgeS005G033082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082E0LogP6 := by
  have hBridge1 : q11EdgeS005G033082E0LogP6 = N3.frac (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441) (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961) := by simp only [q11EdgeS005G033082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082E0LogP5 = N3.frac (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201) (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801) := by simp only [q11EdgeS005G033082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge10 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge9.trans hBridge8
  have hInt11 : (4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (97617792464097869535314502567422565585035809589278494656535074019821834674402382524906970796422875187401297201 : Int) * (9951895257024140496241 : Int) * (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 : Int) = (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441 : Int) * 4120773208596389767467534204846018367467159895197576935650564116433506437134401907211941427451862569656076149745586531306801 * 5284400715100373142818161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082E0LogP5 * (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441) (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441 : Int) * 21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 = (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441 : Int) * 21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082E0LogP5 * (q11EdgeS005G033082E0LogY ^ 2)) = q11EdgeS005G033082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0LogY ^ 2) 5 q11EdgeS005G033082E0LogP5 q11EdgeS005G033082E0LogP6 q11EdgeS005G033082E0LogP5_exact hBridge19
def q11EdgeS005G033082E0LogPositive : QI := ⟨((-547720049133 : Rat) / 274877906944), ((-1095440098265 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082E0LogPositive_exact : logPos q11EdgeS005G033082E0LogArgument q11EdgeS005G033082E0LogK = q11EdgeS005G033082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082E0LogArgument q11EdgeS005G033082E0LogK q11EdgeS005G033082E0LogDown q11EdgeS005G033082E0LogUp q11EdgeS005G033082E0LogY q11EdgeS005G033082E0LogH0 q11EdgeS005G033082E0LogP6 q11EdgeS005G033082E0LogPositive
    q11EdgeS005G033082E0LogDown_exact q11EdgeS005G033082E0LogUp_exact q11EdgeS005G033082E0LogY_exact q11EdgeS005G033082E0LogH0_exact q11EdgeS005G033082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E0LogDown = N3.frac (1199270814105) (1099511627776) := by simp only [q11EdgeS005G033082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082E0LogUp = N3.frac (599635407053) (549755813888) := by simp only [q11EdgeS005G033082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082E0LogY = N3.frac (99759186329) (2298782441881) := by simp only [q11EdgeS005G033082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082E0LogH0 = N3.frac (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508) (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315) := by simp only [q11EdgeS005G033082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082E0LogP6 = N3.frac (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441) (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961) := by simp only [q11EdgeS005G033082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1199270814105 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2298782441881 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2298782441881 ≤ (99759186329 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99759186329 : Int) * (1298859333436771383380472817023166665870403310441394704377309350219144975968334963114525766633092993755023186605792902919781508 : Int) * (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) = (129573150259479616374827681653533606530187248812701525548609875388185600640689354789227318120022294941591791452322631273160291596540604132 : Int) * 2298782441881 * 1298043560707862776752273274526495785752155366987236734729927696676554527697336600771761549647336709441663987169859757361642315 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0) = N3.frac (129573150259479616374827681653533606530187248812701525548609875388185600640689354789227318120022294941591791452322631273160291596540604132) (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (129573150259479616374827681653533606530187248812701525548609875388185600640689354789227318120022294941591791452322631273160291596540604132 : Int) * (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) = (259146300518959232749655363307067213060374497625403051097219750776371201281378709578454636240044589883183582904645262546320583193081208264 : Int) * 1 * 2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) = N3.frac (259146300518959232749655363307067213060374497625403051097219750776371201281378709578454636240044589883183582904645262546320583193081208264) (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (50057865524975799247657296171363121960301360755963452760847146224503819057323193405970113622609610363450949490344348863363172254104495336009034326559144202819641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99759186329 : Int) * (971482045824622472564335464851020321326470952920259901951711616446167064021683375718568501209422284961187698964987148842639264321441 : Int) * (50057865524975799247657296171363121960301360755963452760847146224503819057323193405970113622609610363450949490344348863363172254104495336009034326559144202819641 : Int) = (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * 2298782441881 * 21775816890273221191411818471311052565620464231504813279062020521867288344037822052805906391594717610972043819904042088525641028294858804379245612961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) = N3.frac (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089) (50057865524975799247657296171363121960301360755963452760847146224503819057323193405970113622609610363450949490344348863363172254104495336009034326559144202819641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2298782441881 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (99759186329 : Int) * (99759186329 : Int) * (5284400715100373142818161 : Int) = (9951895257024140496241 : Int) * 2298782441881 * 2298782441881 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) = N3.frac (9951895257024140496241) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082E0LogY ^ 2) = (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogY) := pow_two q11EdgeS005G033082E0LogY
  have hBridge38 : (q11EdgeS005G033082E0LogY ^ 2) = N3.frac (9951895257024140496241) (5284400715100373142818161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5284400715100373142818161 - (9951895257024140496241 : Int) * 1) * (5284400715100373142818161 : Int) = (5274448819843349002321920 : Int) * 1 * 5284400715100373142818161 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2)) = N3.frac (5274448819843349002321920) (5284400715100373142818161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (50057865524975799247657296171363121960301360755963452760847146224503819057323193405970113622609610363450949490344348863363172254104495336009034326559144202819641 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5284400715100373142818161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (49963593598724783190149676482823919851639643959620705457824214842031186977876008118523623607734049836390064775736968193792878276036841402471067539378728882667520 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5274448819843349002321920 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * 5284400715100373142818161 * (49963593598724783190149676482823919851639643959620705457824214842031186977876008118523623607734049836390064775736968193792878276036841402471067539378728882667520 : Int) = (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * 50057865524975799247657296171363121960301360755963452760847146224503819057323193405970113622609610363450949490344348863363172254104495336009034326559144202819641 * (5274448819843349002321920 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))) = N3.frac (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089) (49963593598724783190149676482823919851639643959620705457824214842031186977876008118523623607734049836390064775736968193792878276036841402471067539378728882667520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49963593598724783190149676482823919851639643959620705457824214842031186977876008118523623607734049836390064775736968193792878276036841402471067539378728882667520 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * (24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 : Int) = (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * 1 * 49963593598724783190149676482823919851639643959620705457824214842031186977876008118523623607734049836390064775736968193792878276036841402471067539378728882667520 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2)))) = N3.frac (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089) (24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS005G033082E0LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G033082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G033082E0LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G033082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((599635407053 : Int) * 1099511627776 - (1199270814105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082E0LogUp - q11EdgeS005G033082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1199270814105 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1199270814105 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1199270814105 : Int) = (1 : Int) * 1099511627776 * (1199270814105 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082E0LogUp - q11EdgeS005G033082E0LogDown) / q11EdgeS005G033082E0LogDown) = N3.frac (1) (1199270814105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10706484342583882112174930674890839968208495134204436883819474609006682923830573168255062201657296393512156737657921755812759630579323157672371615581156189143040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((259146300518959232749655363307067213060374497625403051097219750776371201281378709578454636240044589883183582904645262546320583193081208264 : Int) * 24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 - (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * 2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515) * (10706484342583882112174930674890839968208495134204436883819474609006682923830573168255062201657296393512156737657921755812759630579323157672371615581156189143040 : Int) = (929832584312241037569839302159367898027972138578021654689014403764409576750512612855755051901814201369226151648863800981306240012920961552053686272260639293123 : Int) * 2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 * 24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) = N3.frac (929832584312241037569839302159367898027972138578021654689014403764409576750512612855755051901814201369226151648863800981306240012920961552053686272260639293123) (10706484342583882112174930674890839968208495134204436883819474609006682923830573168255062201657296393512156737657921755812759630579323157672371615581156189143040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082E0LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10706484342583882112174930674890839968208495134204436883819474609006682923830573168255062201657296393512156737657921755812759630579323157672371615581156189143040 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1021049913652790271012776439179500576802110207958644569761226139927547733672196690392976970830659522391524957433502364712978327806408229605900918539157504000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((929832584312241037569839302159367898027972138578021654689014403764409576750512612855755051901814201369226151648863800981306240012920961552053686272260639293123 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 10706484342583882112174930674890839968208495134204436883819474609006682923830573168255062201657296393512156737657921755812759630579323157672371615581156189143040) * (1021049913652790271012776439179500576802110207958644569761226139927547733672196690392976970830659522391524957433502364712978327806408229605900918539157504000000000000000000000 : Int) = (-2034537861156598227015587219104114582294502722977813770962534665843542796655155379625855661490329065546763657380619171596776766628361365494484043296023708010523274854779796141 : Int) * 10706484342583882112174930674890839968208495134204436883819474609006682923830573168255062201657296393512156737657921755812759630579323157672371615581156189143040 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogK : Rat) * L2.hi)) = N3.frac (-2034537861156598227015587219104114582294502722977813770962534665843542796655155379625855661490329065546763657380619171596776766628361365494484043296023708010523274854779796141) (1021049913652790271012776439179500576802110207958644569761226139927547733672196690392976970830659522391524957433502364712978327806408229605900918539157504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14989078079617434957044902944847175955491893187886211637347264452609356093362802435557087082320214950917019432721090458137863482811052420741320261813618664800256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((259146300518959232749655363307067213060374497625403051097219750776371201281378709578454636240044589883183582904645262546320583193081208264 : Int) * 24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 + (96914258424696629696626232078135766460972868232378394237908069905526960937601983974550389377301019575888058194190913428483307069574114468780089 : Int) * 2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515) * (14989078079617434957044902944847175955491893187886211637347264452609356093362802435557087082320214950917019432721090458137863482811052420741320261813618664800256 : Int) = (1301765618037137568894885132659070693190639487772150069732062044124246492940401544630410197784920651377383865069632812439498569047185460352843644270102257546479 : Int) * 2983919746151928858819255916633833856405395522781819755223088229616703905421730079222106044248169295318519728546228867352110286880197794515 * 24981796799362391595074838241411959925819821979810352728912107421015593488938004059261811803867024918195032387868484096896439138018420701235533769689364441333760 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) = N3.frac (1301765618037137568894885132659070693190639487772150069732062044124246492940401544630410197784920651377383865069632812439498569047185460352843644270102257546479) (14989078079617434957044902944847175955491893187886211637347264452609356093362802435557087082320214950917019432721090458137863482811052420741320261813618664800256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14989078079617434957044902944847175955491893187886211637347264452609356093362802435557087082320214950917019432721090458137863482811052420741320261813618664800256 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1199270814105 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (74945390398087174785224514724235879777459465939431058186736322263046780466814012177785435411601074754585097163605452290689317414055262103706601309068093324001280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1301765618037137568894885132659070693190639487772150069732062044124246492940401544630410197784920651377383865069632812439498569047185460352843644270102257546479 : Int) * 1199270814105 + (1 : Int) * 14989078079617434957044902944847175955491893187886211637347264452609356093362802435557087082320214950917019432721090458137863482811052420741320261813618664800256) * (74945390398087174785224514724235879777459465939431058186736322263046780466814012177785435411601074754585097163605452290689317414055262103706601309068093324001280 : Int) = (6508828090248180310326701015900353659596458117299071032001318623111990019318455878649385518280176575983189666376805747590495392969423674420910042564759531817131 : Int) * 14989078079617434957044902944847175955491893187886211637347264452609356093362802435557087082320214950917019432721090458137863482811052420741320261813618664800256 * 1199270814105 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogUp - q11EdgeS005G033082E0LogDown) / q11EdgeS005G033082E0LogDown)) = N3.frac (6508828090248180310326701015900353659596458117299071032001318623111990019318455878649385518280176575983189666376805747590495392969423674420910042564759531817131) (74945390398087174785224514724235879777459465939431058186736322263046780466814012177785435411601074754585097163605452290689317414055262103706601309068093324001280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082E0LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (74945390398087174785224514724235879777459465939431058186736322263046780466814012177785435411601074754585097163605452290689317414055262103706601309068093324001280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7147349395569531897089435074256504037614771455710511988328582979492834135705376832750838795814616656740674702034516552990848294644857607241306429774102528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6508828090248180310326701015900353659596458117299071032001318623111990019318455878649385518280176575983189666376805747590495392969423674420910042564759531817131 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 74945390398087174785224514724235879777459465939431058186736322263046780466814012177785435411601074754585097163605452290689317414055262103706601309068093324001280) * (7147349395569531897089435074256504037614771455710511988328582979492834135705376832750838795814616656740674702034516552990848294644857607241306429774102528000000000000000000000 : Int) = (-14241765028090227787667664031808193565304423085786557827047935131972283845096422000771622212489501105642458391670059836230584968063092422724102480117883115051515764032515171653 : Int) * 74945390398087174785224514724235879777459465939431058186736322263046780466814012177785435411601074754585097163605452290689317414055262103706601309068093324001280 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogUp - q11EdgeS005G033082E0LogDown) / q11EdgeS005G033082E0LogDown)) + ((q11EdgeS005G033082E0LogK : Rat) * L2.lo)) = N3.frac (-14241765028090227787667664031808193565304423085786557827047935131972283845096422000771622212489501105642458391670059836230584968063092422724102480117883115051515764032515171653) (7147349395569531897089435074256504037614771455710511988328582979492834135705376832750838795814616656740674702034516552990848294644857607241306429774102528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1021049913652790271012776439179500576802110207958644569761226139927547733672196690392976970830659522391524957433502364712978327806408229605900918539157504000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-2190880196532 : Int) * 1021049913652790271012776439179500576802110207958644569761226139927547733672196690392976970830659522391524957433502364712978327806408229605900918539157504000000000000000000000 ≤ (-2034537861156598227015587219104114582294502722977813770962534665843542796655155379625855661490329065546763657380619171596776766628361365494484043296023708010523274854779796141 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-2034537861156598227015587219104114582294502722977813770962534665843542796655155379625855661490329065546763657380619171596776766628361365494484043296023708010523274854779796141 : Int) * 1099511627776 < ((-2190880196532 : Int)+1) * 1021049913652790271012776439179500576802110207958644569761226139927547733672196690392976970830659522391524957433502364712978327806408229605900918539157504000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogK : Rat) * L2.hi))) = N3.frac (-2190880196532) 1099511627776 := root129_rdn_cert (-2190880196532 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7147349395569531897089435074256504037614771455710511988328582979492834135705376832750838795814616656740674702034516552990848294644857607241306429774102528000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-2190880196530 : Int)-1) * 7147349395569531897089435074256504037614771455710511988328582979492834135705376832750838795814616656740674702034516552990848294644857607241306429774102528000000000000000000000 < (-14241765028090227787667664031808193565304423085786557827047935131972283845096422000771622212489501105642458391670059836230584968063092422724102480117883115051515764032515171653 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-14241765028090227787667664031808193565304423085786557827047935131972283845096422000771622212489501105642458391670059836230584968063092422724102480117883115051515764032515171653 : Int) * 1099511627776 ≤ (-2190880196530 : Int) * 7147349395569531897089435074256504037614771455710511988328582979492834135705376832750838795814616656740674702034516552990848294644857607241306429774102528000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogUp - q11EdgeS005G033082E0LogDown) / q11EdgeS005G033082E0LogDown)) + ((q11EdgeS005G033082E0LogK : Rat) * L2.lo))) = N3.frac (-2190880196530) 1099511627776 := root129_rup_cert (-2190880196530 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082E0LogPositive.lo = N3.frac (-547720049133) (274877906944) := by simp only [q11EdgeS005G033082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082E0LogPositive.hi = N3.frac (-1095440098265) (549755813888) := by simp only [q11EdgeS005G033082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-2190880196532 : Int) * 274877906944 = (-547720049133 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogK : Rat) * L2.hi))) = q11EdgeS005G033082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-2190880196530 : Int) * 549755813888 = (-1095440098265 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082E0LogY * q11EdgeS005G033082E0LogP6) / ((1 : Rat) - (q11EdgeS005G033082E0LogY ^ 2))))) + ((q11EdgeS005G033082E0LogUp - q11EdgeS005G033082E0LogDown) / q11EdgeS005G033082E0LogDown)) + ((q11EdgeS005G033082E0LogK : Rat) * L2.lo))) = q11EdgeS005G033082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082E0LogValue : QI := ⟨((-547720049133 : Rat) / 274877906944), ((-1095440098265 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082E0LogValue_exact : logI q11EdgeS005G033082E0LogArgument = q11EdgeS005G033082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082E0LogArgument q11EdgeS005G033082E0LogK q11EdgeS005G033082E0LogPositive q11EdgeS005G033082E0LogValue q11EdgeS005G033082E0LogK_exact q11EdgeS005G033082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E0LogArgument = N3.frac (5352165449827905669757741700717545268856814481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (5352165449827905669757741700717545268856814481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082E0LogPositive.lo = N3.frac (-547720049133) (274877906944) := by simp only [q11EdgeS005G033082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082E0LogPositive.hi = N3.frac (-1095440098265) (549755813888) := by simp only [q11EdgeS005G033082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082E0LogValue.lo = N3.frac (-547720049133) (274877906944) := by simp only [q11EdgeS005G033082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082E0LogValue.hi = N3.frac (-1095440098265) (549755813888) := by simp only [q11EdgeS005G033082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-547720049133 : Int) * 274877906944 = (-547720049133 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082E0LogPositive.lo = q11EdgeS005G033082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1095440098265 : Int) * 549755813888 = (-1095440098265 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082E0LogPositive.hi = q11EdgeS005G033082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082E0AtanMagnitude : Rat := ((16976180818253340879191 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082E0AtanReduced : Rat := ((16976180818253340879191 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082E0AtanRatio : Rat := ((-3256886704936636483236 : Rat) / 301622620730053340879191)
def q11EdgeS005G033082E0AtanDown : Rat := ((-11872401327 : Rat) / 1099511627776)
def q11EdgeS005G033082E0AtanUp : Rat := ((-5936200663 : Rat) / 549755813888)
def q11EdgeS005G033082E0AtanIndex : Nat := 1
theorem q11EdgeS005G033082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082E0AtanArgument = q11EdgeS005G033082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082E0AtanArgument = N3.frac (-16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-16976180818253340879191 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082E0AtanArgument) = N3.frac (16976180818253340879191) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-16976180818253340879191) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082E0AtanMagnitude = N3.frac (16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16976180818253340879191 : Int) * 71161609977950000000000 = (16976180818253340879191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082E0AtanArgument) = q11EdgeS005G033082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082E0AtanMagnitude = q11EdgeS005G033082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G033082E0AtanMagnitude = N3.frac (16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (16976180818253340879191 : Int) * 1 ≤ (1 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082E0AtanReduced = N3.frac (16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16976180818253340879191 : Int) * 71161609977950000000000 = (16976180818253340879191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082E0AtanMagnitude = q11EdgeS005G033082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082E0AtanIndex_exact : atIdx q11EdgeS005G033082E0AtanReduced = q11EdgeS005G033082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G033082E0AtanReduced = N3.frac (16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 71161609977950000000000 ≤ (16976180818253340879191 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (16976180818253340879191 : Int) * 8 < (3 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082E0AtanIndex]
theorem q11EdgeS005G033082E0AtanRatio_exact : (q11EdgeS005G033082E0AtanReduced - (q11EdgeS005G033082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082E0AtanReduced * ((q11EdgeS005G033082E0AtanIndex : Rat) / 4)) = q11EdgeS005G033082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G033082E0AtanReduced = N3.frac (16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16976180818253340879191 : Int) * 4 - (1 : Int) * 71161609977950000000000) * (71161609977950000000000 : Int) = (-814221676234159120809 : Int) * 71161609977950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082E0AtanReduced - ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-814221676234159120809) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16976180818253340879191 : Int) * (1 : Int) * (284646439911800000000000 : Int) = (16976180818253340879191 : Int) * 71161609977950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082E0AtanReduced * ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (16976180818253340879191) (284646439911800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 284646439911800000000000 + (16976180818253340879191 : Int) * 1) * (284646439911800000000000 : Int) = (301622620730053340879191 : Int) * 1 * 284646439911800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082E0AtanReduced * ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (301622620730053340879191) (284646439911800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (284646439911800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (301622620730053340879191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (301622620730053340879191 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-814221676234159120809 : Int) * 284646439911800000000000 * (301622620730053340879191 : Int) = (-3256886704936636483236 : Int) * 71161609977950000000000 * (301622620730053340879191 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082E0AtanReduced - ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082E0AtanReduced * ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3256886704936636483236) (301622620730053340879191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082E0AtanRatio = N3.frac (-3256886704936636483236) (301622620730053340879191) := by simp only [q11EdgeS005G033082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (301622620730053340879191 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (301622620730053340879191 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3256886704936636483236 : Int) * 301622620730053340879191 = (-3256886704936636483236 : Int) * 301622620730053340879191 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082E0AtanReduced - ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082E0AtanReduced * ((q11EdgeS005G033082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082E0AtanDown_exact : rdn q11EdgeS005G033082E0AtanRatio = q11EdgeS005G033082E0AtanDown := by
  have hBridge1 : q11EdgeS005G033082E0AtanRatio = N3.frac (-3256886704936636483236) (301622620730053340879191) := by simp only [q11EdgeS005G033082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (301622620730053340879191 : Nat) := by decide +kernel
  have hInt3 : (-11872401327 : Int) * 301622620730053340879191 ≤ (-3256886704936636483236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3256886704936636483236 : Int) * 1099511627776 < ((-11872401327 : Int)+1) * 301622620730053340879191 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082E0AtanRatio) = N3.frac (-11872401327) 1099511627776 := root129_rdn_cert (-11872401327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11872401327 : Int) * 1099511627776 = (-11872401327 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082E0AtanRatio) = q11EdgeS005G033082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082E0AtanUp_exact : rup q11EdgeS005G033082E0AtanRatio = q11EdgeS005G033082E0AtanUp := by
  have hBridge1 : q11EdgeS005G033082E0AtanRatio = N3.frac (-3256886704936636483236) (301622620730053340879191) := by simp only [q11EdgeS005G033082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (301622620730053340879191 : Nat) := by decide +kernel
  have hInt3 : ((-11872401326 : Int)-1) * 301622620730053340879191 < (-3256886704936636483236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3256886704936636483236 : Int) * 1099511627776 ≤ (-11872401326 : Int) * 301622620730053340879191 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082E0AtanRatio) = N3.frac (-11872401326) 1099511627776 := root129_rup_cert (-11872401326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082E0AtanUp = N3.frac (-5936200663) (549755813888) := by simp only [q11EdgeS005G033082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11872401326 : Int) * 549755813888 = (-5936200663 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082E0AtanRatio) = q11EdgeS005G033082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082E0AtanH0 : Rat := ((994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G033082E0AtanH1 : Rat := ((822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G033082E0AtanH2 : Rat := ((136035894774687945400359270678088579766847838384361847172104656448625060157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G033082E0AtanH3 : Rat := ((16075060258878773753394806833930277048244451328711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G033082E0AtanH4 : Rat := ((13296915430541496759519575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082E0AtanP1 : Rat := ((140953913269351360929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082E0AtanP2 : Rat := ((19868005665943825662185885988304427743041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082E0AtanP3 : Rat := ((2800473147472427430341969152797864329532817259177637259045089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082E0AtanP4 : Rat := ((394737649141975959432053925077953614462613959799391589283956249069749037123927681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082E0AtanP5 : Rat := ((55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082E0AtanP6 : Rat := ((7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082E0AtanH6_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 6 0 = q11EdgeS005G033082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082E0AtanH5_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 5 1 = q11EdgeS005G033082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-140953913269351360929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH6)) = q11EdgeS005G033082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E0AtanDown ^ 2) 5 0 q11EdgeS005G033082E0AtanH6 q11EdgeS005G033082E0AtanH5 q11EdgeS005G033082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70c6764deb2383ea : q11EdgeS005G033082E0AtanH4 = N3.frac (13296915430541496759519575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanH4_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 4 2 = q11EdgeS005G033082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH4 = N3.frac (13296915430541496759519575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70c6764deb2383ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140953913269351360929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-140953913269351360929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH5) = N3.frac (-140953913269351360929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-140953913269351360929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296915430541496759519575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH5)) = N3.frac (13296915430541496759519575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296915430541496759519575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296915430541496759519575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH5)) = q11EdgeS005G033082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E0AtanDown ^ 2) 4 1 q11EdgeS005G033082E0AtanH5 q11EdgeS005G033082E0AtanH4 q11EdgeS005G033082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3fd437d1bbd09c57 : q11EdgeS005G033082E0AtanH3 = N3.frac (16075060258878773753394806833930277048244451328711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanH3_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 3 3 = q11EdgeS005G033082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH3 = N3.frac (16075060258878773753394806833930277048244451328711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd437d1bbd09c57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E0AtanH4 = N3.frac (13296915430541496759519575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70c6764deb2383ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140953913269351360929 : Int) * (13296915430541496759519575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-208250251594049549389475135548023995829520575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH4) = N3.frac (-208250251594049549389475135548023995829520575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-208250251594049549389475135548023995829520575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075060258878773753394806833930277048244451328711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH4)) = N3.frac (16075060258878773753394806833930277048244451328711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075060258878773753394806833930277048244451328711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075060258878773753394806833930277048244451328711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH4)) = q11EdgeS005G033082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E0AtanDown ^ 2) 3 2 q11EdgeS005G033082E0AtanH4 q11EdgeS005G033082E0AtanH3 q11EdgeS005G033082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb0504dd7d1745d4 : q11EdgeS005G033082E0AtanH2 = N3.frac (136035894774687945400359270678088579766847838384361847172104656448625060157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanH2_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 2 4 = q11EdgeS005G033082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH2 = N3.frac (136035894774687945400359270678088579766847838384361847172104656448625060157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb0504dd7d1745d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E0AtanH3 = N3.frac (16075060258878773753394806833930277048244451328711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd437d1bbd09c57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-140953913269351360929 : Int) * (16075060258878773753394806833930277048244451328711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2265842649529595510927375823229190373684335012162520651804210181332519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH3) = N3.frac (-2265842649529595510927375823229190373684335012162520651804210181332519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2265842649529595510927375823229190373684335012162520651804210181332519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136035894774687945400359270678088579766847838384361847172104656448625060157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH3)) = N3.frac (136035894774687945400359270678088579766847838384361847172104656448625060157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136035894774687945400359270678088579766847838384361847172104656448625060157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136035894774687945400359270678088579766847838384361847172104656448625060157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH3)) = q11EdgeS005G033082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E0AtanDown ^ 2) 2 3 q11EdgeS005G033082E0AtanH3 q11EdgeS005G033082E0AtanH2 q11EdgeS005G033082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_942b0ba0d6160464 : q11EdgeS005G033082E0AtanH1 = N3.frac (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanH1_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 1 5 = q11EdgeS005G033082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH1 = N3.frac (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_942b0ba0d6160464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E0AtanH2 = N3.frac (136035894774687945400359270678088579766847838384361847172104656448625060157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb0504dd7d1745d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-140953913269351360929 : Int) * (136035894774687945400359270678088579766847838384361847172104656448625060157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-19174791713589972650867428722780364001434874116480639152105843898945084998644700265142444405853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH2) = N3.frac (-19174791713589972650867428722780364001434874116480639152105843898945084998644700265142444405853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-19174791713589972650867428722780364001434874116480639152105843898945084998644700265142444405853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH2)) = N3.frac (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH2)) = q11EdgeS005G033082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E0AtanDown ^ 2) 1 4 q11EdgeS005G033082E0AtanH2 q11EdgeS005G033082E0AtanH1 q11EdgeS005G033082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43fdf066f2cc82b5 : q11EdgeS005G033082E0AtanH0 = N3.frac (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanH0_exact : hsum (-q11EdgeS005G033082E0AtanDown ^ 2) 0 6 = q11EdgeS005G033082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge8 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (-140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082E0AtanH0 = N3.frac (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43fdf066f2cc82b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082E0AtanH1 = N3.frac (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_942b0ba0d6160464
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-140953913269351360929 : Int) * (822297484454409611804130754589109223030036936484961874512154701479857759170550677658044976137364201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-38635349435130883804963889805879617967637901385684693251888528559153542878095390031543756854036906148386296728758234243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH1) = N3.frac (-38635349435130883804963889805879617967637901385684693251888528559153542878095390031543756854036906148386296728758234243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-38635349435130883804963889805879617967637901385684693251888528559153542878095390031543756854036906148386296728758234243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH1)) = N3.frac (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082E0AtanDown ^ 2)) * q11EdgeS005G033082E0AtanH1)) = q11EdgeS005G033082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082E0AtanDown ^ 2) 0 5 q11EdgeS005G033082E0AtanH1 q11EdgeS005G033082E0AtanH0 q11EdgeS005G033082E0AtanH1_exact hBridge33
theorem q11EdgeS005G033082E0AtanP0_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0caa313c8cf681fa : q11EdgeS005G033082E0AtanP1 = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanP1_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP1 = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0caa313c8cf681fa
  have hBridge2 : q11EdgeS005G033082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge10 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140953913269351360929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E0AtanP0 * (q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140953913269351360929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (140953913269351360929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E0AtanP0 * (q11EdgeS005G033082E0AtanDown ^ 2)) = q11EdgeS005G033082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0AtanDown ^ 2) 0 q11EdgeS005G033082E0AtanP0 q11EdgeS005G033082E0AtanP1 q11EdgeS005G033082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd401bad3a84dca2 : q11EdgeS005G033082E0AtanP2 = N3.frac (19868005665943825662185885988304427743041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanP2_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP2 = N3.frac (19868005665943825662185885988304427743041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd401bad3a84dca2
  have hBridge2 : q11EdgeS005G033082E0AtanP1 = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0caa313c8cf681fa
  have hBridge3 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge10 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140953913269351360929 : Int) * (140953913269351360929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19868005665943825662185885988304427743041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E0AtanP1 * (q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (19868005665943825662185885988304427743041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19868005665943825662185885988304427743041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19868005665943825662185885988304427743041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E0AtanP1 * (q11EdgeS005G033082E0AtanDown ^ 2)) = q11EdgeS005G033082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0AtanDown ^ 2) 1 q11EdgeS005G033082E0AtanP1 q11EdgeS005G033082E0AtanP2 q11EdgeS005G033082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6da0ec695133b3b2 : q11EdgeS005G033082E0AtanP3 = N3.frac (2800473147472427430341969152797864329532817259177637259045089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanP3_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP3 = N3.frac (2800473147472427430341969152797864329532817259177637259045089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6da0ec695133b3b2
  have hBridge2 : q11EdgeS005G033082E0AtanP2 = N3.frac (19868005665943825662185885988304427743041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd401bad3a84dca2
  have hBridge3 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge10 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19868005665943825662185885988304427743041 : Int) * (140953913269351360929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2800473147472427430341969152797864329532817259177637259045089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E0AtanP2 * (q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (2800473147472427430341969152797864329532817259177637259045089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2800473147472427430341969152797864329532817259177637259045089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2800473147472427430341969152797864329532817259177637259045089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E0AtanP2 * (q11EdgeS005G033082E0AtanDown ^ 2)) = q11EdgeS005G033082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0AtanDown ^ 2) 2 q11EdgeS005G033082E0AtanP2 q11EdgeS005G033082E0AtanP3 q11EdgeS005G033082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df6fd84f2351cd5b : q11EdgeS005G033082E0AtanP4 = N3.frac (394737649141975959432053925077953614462613959799391589283956249069749037123927681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanP4_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP4 = N3.frac (394737649141975959432053925077953614462613959799391589283956249069749037123927681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df6fd84f2351cd5b
  have hBridge2 : q11EdgeS005G033082E0AtanP3 = N3.frac (2800473147472427430341969152797864329532817259177637259045089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6da0ec695133b3b2
  have hBridge3 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge10 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2800473147472427430341969152797864329532817259177637259045089 : Int) * (140953913269351360929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (394737649141975959432053925077953614462613959799391589283956249069749037123927681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E0AtanP3 * (q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (394737649141975959432053925077953614462613959799391589283956249069749037123927681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (394737649141975959432053925077953614462613959799391589283956249069749037123927681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (394737649141975959432053925077953614462613959799391589283956249069749037123927681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E0AtanP3 * (q11EdgeS005G033082E0AtanDown ^ 2)) = q11EdgeS005G033082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0AtanDown ^ 2) 3 q11EdgeS005G033082E0AtanP3 q11EdgeS005G033082E0AtanP4 q11EdgeS005G033082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87e19f00f599f234 : q11EdgeS005G033082E0AtanP5 = N3.frac (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanP5_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP5 = N3.frac (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87e19f00f599f234
  have hBridge2 : q11EdgeS005G033082E0AtanP4 = N3.frac (394737649141975959432053925077953614462613959799391589283956249069749037123927681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df6fd84f2351cd5b
  have hBridge3 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge10 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (394737649141975959432053925077953614462613959799391589283956249069749037123927681 : Int) * (140953913269351360929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E0AtanP4 * (q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E0AtanP4 * (q11EdgeS005G033082E0AtanDown ^ 2)) = q11EdgeS005G033082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0AtanDown ^ 2) 4 q11EdgeS005G033082E0AtanP4 q11EdgeS005G033082E0AtanP5 q11EdgeS005G033082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57f1db3331f80a54 : q11EdgeS005G033082E0AtanP6 = N3.frac (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanP6_exact : (q11EdgeS005G033082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G033082E0AtanP6 = N3.frac (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_57f1db3331f80a54
  have hBridge2 : q11EdgeS005G033082E0AtanP5 = N3.frac (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87e19f00f599f234
  have hBridge3 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11872401327 : Int) * (-11872401327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (140953913269351360929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082E0AtanDown ^ 2) = (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanDown) := pow_two q11EdgeS005G033082E0AtanDown
  have hBridge10 : (q11EdgeS005G033082E0AtanDown ^ 2) = N3.frac (140953913269351360929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55639816361305727040182592179970610616461838311988586591582321827013565022830865959783017907124975649 : Int) * (140953913269351360929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082E0AtanP5 * (q11EdgeS005G033082E0AtanDown ^ 2)) = N3.frac (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082E0AtanP5 * (q11EdgeS005G033082E0AtanDown ^ 2)) = q11EdgeS005G033082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082E0AtanDown ^ 2) 5 q11EdgeS005G033082E0AtanP5 q11EdgeS005G033082E0AtanP6 q11EdgeS005G033082E0AtanP5_exact hBridge19
def q11EdgeS005G033082E0AtanSeries : QI := ⟨((-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287 : Rat) / (5005 * 2 ^ 520)), ((-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G033082E0AtanShifted : QI := ⟨((383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Rat) / (477313995361328125 * 2 ^ 520)), ((383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082E0AtanPositive : QI := ⟨((383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Rat) / (477313995361328125 * 2 ^ 520)), ((383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082E0AtanValue : QI := ⟨((-128742474363 : Rat) / 549755813888), ((-64371237181 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d0fa9547793286f4 : q11EdgeS005G033082E0AtanSeries.lo = N3.frac (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90cc269ad70f8d80 : q11EdgeS005G033082E0AtanSeries.hi = N3.frac (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanSeries_exact : atser q11EdgeS005G033082E0AtanRatio = q11EdgeS005G033082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082E0AtanRatio q11EdgeS005G033082E0AtanDown q11EdgeS005G033082E0AtanUp q11EdgeS005G033082E0AtanH0 q11EdgeS005G033082E0AtanP6 q11EdgeS005G033082E0AtanSeries
    q11EdgeS005G033082E0AtanDown_exact q11EdgeS005G033082E0AtanUp_exact q11EdgeS005G033082E0AtanH0_exact q11EdgeS005G033082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E0AtanDown = N3.frac (-11872401327) (1099511627776) := by simp only [q11EdgeS005G033082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082E0AtanUp = N3.frac (-5936200663) (549755813888) := by simp only [q11EdgeS005G033082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082E0AtanH0 = N3.frac (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43fdf066f2cc82b5
  have hBridge7 : q11EdgeS005G033082E0AtanP6 = N3.frac (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_57f1db3331f80a54
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11872401327 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-11872401327 : Int) * (994127567714024676133723917331353691998969092337865367746551963739590180933605764542381917255999028196674334912779026715517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-11802681454135268921440769065576401871594909934504058324381506533976366346552311177847824622170927061072906790805320146035072482291059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanH0) = N3.frac (-11802681454135268921440769065576401871594909934504058324381506533976366346552311177847824622170927061072906790805320146035072482291059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G033082E0AtanDown) = N3.frac (11872401327) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11872401327) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11872401327 : Int) * (7842649849714124274380982955965034063719715190015237891550139017900730973691710348853443707413471552583154053744135017921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) = N3.frac (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) / (13 : Rat)) = N3.frac (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-11802681454135268921440769065576401871594909934504058324381506533976366346552311177847824622170927061072906790805320146035072482291059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanH0) - (((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) / (13 : Rat))) = N3.frac (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-11802681454135268921440769065576401871594909934504058324381506533976366346552311177847824622170927061072906790805320146035072482291059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (93111086482942319605803694149963652983706149177998967493860552563159115166327464034627258000415499398564988465517297905232449181167 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-185491362557681222628469978186035016288565392314475859564552844799788531699059905521102041913451762948930472886430096049961691043263338794693384843632344695697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanH0) + (((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) / (13 : Rat))) = N3.frac (-185491362557681222628469978186035016288565392314475859564552844799788531699059905521102041913451762948930472886430096049961691043263338794693384843632344695697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5936200663 : Int) * 1099511627776 - (-11872401327 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G033082E0AtanUp - q11EdgeS005G033082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-185491362557681222628469978186035016288565392314475859564552844799788531699059905521102041913451762948930472886430096049961691043263338794693384843632344695697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanH0) + (((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G033082E0AtanUp - q11EdgeS005G033082E0AtanDown)) = N3.frac (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G033082E0AtanSeries.lo = N3.frac (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0fa9547793286f4
  have hBridge53 : q11EdgeS005G033082E0AtanSeries.hi = N3.frac (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cc269ad70f8d80
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanH0) - (((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) / (13 : Rat))) = q11EdgeS005G033082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G033082E0AtanDown * q11EdgeS005G033082E0AtanH0) + (((-q11EdgeS005G033082E0AtanDown) * q11EdgeS005G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G033082E0AtanUp - q11EdgeS005G033082E0AtanDown)) = q11EdgeS005G033082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5e8b888a9df10b60 : q11EdgeS005G033082E0AtanShifted.lo = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0ebcdc2e472f18d : q11EdgeS005G033082E0AtanShifted.hi = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanShifted_exact : atanS q11EdgeS005G033082E0AtanReduced = q11EdgeS005G033082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082E0AtanReduced q11EdgeS005G033082E0AtanRatio q11EdgeS005G033082E0AtanIndex q11EdgeS005G033082E0AtanSeries q11EdgeS005G033082E0AtanShifted
    q11EdgeS005G033082E0AtanIndex_exact q11EdgeS005G033082E0AtanRatio_exact q11EdgeS005G033082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082E0AtanSeries.lo = N3.frac (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0fa9547793286f4
  have hBridge9 : q11EdgeS005G033082E0AtanSeries.hi = N3.frac (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cc269ad70f8d80
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-185491362557681222628470049881571608154151488783320355036565642253523398758264875793727515545970441021077779549418756369896227938304457243012771872618214194287 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082E0AtanSeries.lo) = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-185491362542056871134138437067970122153450594954204125860514664189738451116134919968309114984749630903097695570775162259699050895671621676418546975674362364817 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082E0AtanSeries.hi) = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082E0AtanShifted.lo = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e8b888a9df10b60
  have hBridge21 : q11EdgeS005G033082E0AtanShifted.hi = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0ebcdc2e472f18d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082E0AtanSeries.lo) = q11EdgeS005G033082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082E0AtanSeries.hi) = q11EdgeS005G033082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b6d167e038338209 : q11EdgeS005G033082E0AtanPositive.lo = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19f866fdbfc7d9c5 : q11EdgeS005G033082E0AtanPositive.hi = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082E0AtanPositive_exact : atanP q11EdgeS005G033082E0AtanMagnitude = q11EdgeS005G033082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082E0AtanMagnitude q11EdgeS005G033082E0AtanReduced q11EdgeS005G033082E0AtanShifted q11EdgeS005G033082E0AtanPositive
    q11EdgeS005G033082E0AtanReduced_exact q11EdgeS005G033082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E0AtanMagnitude = N3.frac (16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (16976180818253340879191 : Int) * 1 ≤ (1 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082E0AtanShifted.lo = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e8b888a9df10b60
  have hBridge10 : q11EdgeS005G033082E0AtanShifted.hi = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0ebcdc2e472f18d
  have hBridge11 : q11EdgeS005G033082E0AtanPositive.lo = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6d167e038338209
  have hBridge12 : q11EdgeS005G033082E0AtanPositive.hi = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19f866fdbfc7d9c5
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G033082E0AtanShifted.lo = q11EdgeS005G033082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G033082E0AtanShifted.hi = q11EdgeS005G033082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G033082E0AtanValue_exact : atanI q11EdgeS005G033082E0AtanArgument = q11EdgeS005G033082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082E0AtanArgument q11EdgeS005G033082E0AtanMagnitude q11EdgeS005G033082E0AtanPositive q11EdgeS005G033082E0AtanValue
    q11EdgeS005G033082E0AtanMagnitude_exact q11EdgeS005G033082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E0AtanArgument = N3.frac (-16976180818253340879191) (71161609977950000000000) := by simp only [q11EdgeS005G033082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-16976180818253340879191 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082E0AtanPositive.lo = N3.frac (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6d167e038338209
  have hBridge10 : q11EdgeS005G033082E0AtanPositive.hi = N3.frac (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19f866fdbfc7d9c5
  have hBridge11 : (-q11EdgeS005G033082E0AtanPositive.hi) = N3.frac (-383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-257484948726 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1617151190414108720878232036298098250732735760434159735521087011845219539496623562292107445319986653224810592523831442011520634412907379935947414080275363385821494824023359488 rfl
  have hInt14 : (-383666548097566222083002347287966019553167431292557963049894598834206217445720997230979838234724524142135086142697838433911262980229257080318096269648615120748563753854049087 : Int) * 1099511627776 < ((-257484948726 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21180808837910285063369406964115124951693583610394191615300317886895425603916052426969235889128377429208192882012373528592602488308259287243513978207324614178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082E0AtanPositive.hi)) = N3.frac (-257484948726) 1099511627776 := root129_rdn_cert (-257484948726 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082E0AtanPositive.lo) = N3.frac (-383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-257484948724 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1617151194016846405370321434857658156779178601423142298142011047779595692903035960863025469689467857801806139293055803172307749034067516723775958806584166342658318039215243263 rfl
  have hInt19 : (-383666548096076167806660916137285936504901467992947958412320927327228927176236549233062467992212195168474283780241118638888437254564431902069688863138983617476322827912864961 : Int) * 1099511627776 ≤ (-257484948724 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21180805235172600571280008404555218905250742621411628994376281952519272197503653856051211519647172852212646112788012367805487867148122499414969251898521657341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082E0AtanPositive.lo)) = N3.frac (-257484948724) 1099511627776 := root129_rup_cert (-257484948724 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082E0AtanValue.lo = N3.frac (-128742474363) (549755813888) := by simp only [q11EdgeS005G033082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082E0AtanValue.hi = N3.frac (-64371237181) (274877906944) := by simp only [q11EdgeS005G033082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-257484948726 : Int) * 549755813888 = (-128742474363 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082E0AtanPositive.hi)) = q11EdgeS005G033082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-257484948724 : Int) * 274877906944 = (-64371237181 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082E0AtanPositive.lo)) = q11EdgeS005G033082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082E0 : EV := ⟨⟨((1493560021 : Rat) / 17179869184), ((47793920673 : Rat) / 549755813888)⟩, ⟨((-547720049133 : Rat) / 549755813888), ((-1095440098265 : Rat) / 1099511627776)⟩, ⟨((-128742474363 : Rat) / 549755813888), ((-64371237181 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G033082E0AtU_exact : edge q11EdgeS005G033082E0U q11EdgeS005G033082Y = q11EdgeS005G033082E0 := by
  refine q11Edge082_exact q11EdgeS005G033082E0U q11EdgeS005G033082Y q11EdgeS005G033082E0LogArgument q11EdgeS005G033082E0AtanArgument q11EdgeS005G033082E0LogValue q11EdgeS005G033082E0AtanValue q11EdgeS005G033082E0
    q11EdgeS005G033082E0LogArgument_exact q11EdgeS005G033082E0AtanArgument_exact q11EdgeS005G033082E0LogValue_exact q11EdgeS005G033082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082E0U = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-16976180818253340879191 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082E0LogValue.lo = N3.frac (-547720049133) (274877906944) := by simp only [q11EdgeS005G033082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082E0LogValue.hi = N3.frac (-1095440098265) (549755813888) := by simp only [q11EdgeS005G033082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-547720049133 : Int) * (549755813888 : Int) = (-547720049133 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) = N3.frac (-547720049133) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1095440098265 : Int) * (1099511627776 : Int) = (-1095440098265 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) = N3.frac (-1095440098265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082E0AtanValue.lo = N3.frac (-128742474363) (549755813888) := by simp only [q11EdgeS005G033082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082E0AtanValue.hi = N3.frac (-64371237181) (274877906944) := by simp only [q11EdgeS005G033082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1095440098265 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2194951726041 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2194951726041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-16976180818253340879191 : Int) * (-2194951726041 : Int) * (217846640098255968330422765486080000 : Int) = (37261897388609286281595029909712831 : Int) * 198130364968397742205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) - (1 : Rat))) = N3.frac (37261897388609286281595029909712831) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-128742474363 : Int) * (170192687576762475258142785536 : Int) = (-14314877731587551359837265625 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.lo) = N3.frac (-14314877731587551359837265625) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((37261897388609286281595029909712831 : Int) * 170192687576762475258142785536 + (-14314877731587551359837265625 : Int) * 217846640098255968330422765486080000) * (217846640098255968330422765486080000 : Int) = (18938853892177220541003329909712831 : Int) * 217846640098255968330422765486080000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.lo)) = N3.frac (18938853892177220541003329909712831) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-547720049133 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1097475863021 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1097475863021) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-16976180818253340879191 : Int) * (-1097475863021 : Int) * (108923320049127984165211382743040000 : Int) = (18630948694313131231206641625296011 : Int) * 198130364968397742205000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) - (1 : Rat))) = N3.frac (18630948694313131231206641625296011) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (85096343788381237629071392768 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-64371237181 : Int) * (85096343788381237629071392768 : Int) = (-7157438865738180672123359375 : Int) * 39626072993679548441 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.hi) = N3.frac (-7157438865738180672123359375) (85096343788381237629071392768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (85096343788381237629071392768 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((18630948694313131231206641625296011 : Int) * 85096343788381237629071392768 + (-7157438865738180672123359375 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (9469426946168259970888741625296011 : Int) * 108923320049127984165211382743040000 * 85096343788381237629071392768 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.hi)) = N3.frac (9469426946168259970888741625296011) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (217846640098255968330422765486080000 : Nat) := by decide +kernel
  have hInt79 : (95587841344 : Int) * 217846640098255968330422765486080000 ≤ (18938853892177220541003329909712831 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (18938853892177220541003329909712831 : Int) * 1099511627776 < ((95587841344 : Int)+1) * 217846640098255968330422765486080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.lo))) = N3.frac (95587841344) 1099511627776 := root129_rdn_cert (95587841344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt83 : ((95587841346 : Int)-1) * 108923320049127984165211382743040000 < (9469426946168259970888741625296011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9469426946168259970888741625296011 : Int) * 1099511627776 ≤ (95587841346 : Int) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.hi))) = N3.frac (95587841346) 1099511627776 := root129_rup_cert (95587841346 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082E0.g.lo = N3.frac (1493560021) (17179869184) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (95587841344 : Int) * 17179869184 = (1493560021 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.lo))) = q11EdgeS005G033082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082E0.g.hi = N3.frac (47793920673) (549755813888) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (95587841346 : Int) * 549755813888 = (47793920673 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082E0AtanValue.hi))) = q11EdgeS005G033082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082E0.l.lo = N3.frac (-547720049133) (549755813888) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-547720049133 : Int) * 549755813888 = (-547720049133 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.lo) = q11EdgeS005G033082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082E0.l.hi = N3.frac (-1095440098265) (1099511627776) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1095440098265 : Int) * 1099511627776 = (-1095440098265 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082E0LogValue.hi) = q11EdgeS005G033082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082E0.a.lo = N3.frac (-128742474363) (549755813888) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-128742474363 : Int) * 549755813888 = (-128742474363 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082E0AtanValue.lo = q11EdgeS005G033082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082E0.a.hi = N3.frac (-64371237181) (274877906944) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-64371237181 : Int) * 274877906944 = (-64371237181 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082E0AtanValue.hi = q11EdgeS005G033082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082E0_exact : edge (q11EdgeS005G033082X) q11EdgeS005G033082Y = q11EdgeS005G033082E0 := by
  rw [q11EdgeS005G033082E0U_exact]
  exact q11EdgeS005G033082E0AtU_exact

end Li2Lean.P0.Q11Data
end
