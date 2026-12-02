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

def q11EdgeS005G033082F02U : Rat := ((478349731602741014633309 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082F02LogArgument : Rat := ((233882440459068238787803780800948814071732289481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082F02AtanArgument : Rat := ((478349731602741014633309 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082F02U_exact : q11EdgeS005G033082X + frequencyEdge 2 = q11EdgeS005G033082F02U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 2 + (5 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (478349731602741014633309 : Int) * 198130364968397742205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X + frequencyEdge 2) = N3.frac (478349731602741014633309) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082F02U = N3.frac (478349731602741014633309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (478349731602741014633309 : Int) * 198130364968397742205000 = (478349731602741014633309 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X + frequencyEdge 2) = q11EdgeS005G033082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082F02LogArgument_exact : q11EdgeS005G033082F02U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082F02LogArgument := by
  have hBridge1 : q11EdgeS005G033082F02U = N3.frac (478349731602741014633309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (478349731602741014633309 : Int) * (478349731602741014633309 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (228818465724414365788317578300948814071732289481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02U * q11EdgeS005G033082F02U) = N3.frac (228818465724414365788317578300948814071732289481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02U ^ 2) = (q11EdgeS005G033082F02U * q11EdgeS005G033082F02U) := pow_two q11EdgeS005G033082F02U
  have hBridge8 : (q11EdgeS005G033082F02U ^ 2) = N3.frac (228818465724414365788317578300948814071732289481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((228818465724414365788317578300948814071732289481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (233882440459068238787803780800948814071732289481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082F02U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (233882440459068238787803780800948814071732289481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082F02LogArgument = N3.frac (233882440459068238787803780800948814071732289481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (233882440459068238787803780800948814071732289481 : Int) * 39255641522510491257503812347741638262025000000 = (233882440459068238787803780800948814071732289481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082F02U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082F02AtanArgument_exact : q11EdgeS005G033082F02U / q11EdgeS005G033082Y = q11EdgeS005G033082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G033082F02U = N3.frac (478349731602741014633309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (478349731602741014633309 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (478349731602741014633309 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02U / q11EdgeS005G033082Y) = N3.frac (478349731602741014633309) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082F02AtanArgument = N3.frac (478349731602741014633309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (478349731602741014633309 : Int) * 71161609977950000000000 = (478349731602741014633309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F02U / q11EdgeS005G033082Y) = q11EdgeS005G033082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082F02LogK : Int := 3
def q11EdgeS005G033082F02LogDown : Rat := ((818851930715 : Rat) / 1099511627776)
def q11EdgeS005G033082F02LogUp : Rat := ((204712982679 : Rat) / 274877906944)
def q11EdgeS005G033082F02LogY : Rat := ((-280659697061 : Rat) / 1918363558491)
theorem q11EdgeS005G033082F02LogK_exact : logRed q11EdgeS005G033082F02LogArgument = q11EdgeS005G033082F02LogK := by
  have hBridge1 : q11EdgeS005G033082F02LogArgument = N3.frac (233882440459068238787803780800948814071732289481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (9281566789907801725335829422018445125237348921 : Int) * 233882440459068238787803780800948814071732289481 + (-55298943232469406564363380702617546733776552007 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082F02LogArgument.num = (233882440459068238787803780800948814071732289481 : Int) ∧ q11EdgeS005G033082F02LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (9281566789907801725335829422018445125237348921) (-55298943232469406564363380702617546733776552007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 157 ≤ 233882440459068238787803780800948814071732289481 := by decide +kernel
  have hInt6 : (233882440459068238787803780800948814071732289481 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 233882440459068238787803780800948814071732289481 = 157 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (314045132180083930060030498781933106096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (233882440459068238787803780800948814071732289481 : Int) * 1 * (314045132180083930060030498781933106096200000000 : Int) = (233882440459068238787803780800948814071732289481 : Int) * 39255641522510491257503812347741638262025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F02LogArgument / pow2z (3 : Int)) = N3.frac (233882440459068238787803780800948814071732289481) (314045132180083930060030498781933106096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (314045132180083930060030498781933106096200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (233882440459068238787803780800948814071732289481 : Int) * 3 ≤ (4 : Int) * 314045132180083930060030498781933106096200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (314045132180083930060030498781933106096200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 314045132180083930060030498781933106096200000000 ≤ (233882440459068238787803780800948814071732289481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (157 : Int) - 154 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 233882440459068238787803780800948814071732289481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G033082F02LogDown_exact : rdn (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK) = q11EdgeS005G033082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogArgument = N3.frac (233882440459068238787803780800948814071732289481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (314045132180083930060030498781933106096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (233882440459068238787803780800948814071732289481 : Int) * 1 * (314045132180083930060030498781933106096200000000 : Int) = (233882440459068238787803780800948814071732289481 : Int) * 39255641522510491257503812347741638262025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK) = N3.frac (233882440459068238787803780800948814071732289481) (314045132180083930060030498781933106096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (314045132180083930060030498781933106096200000000 : Nat) := by decide +kernel
  have hInt17 : (818851930715 : Int) * 314045132180083930060030498781933106096200000000 ≤ (233882440459068238787803780800948814071732289481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (233882440459068238787803780800948814071732289481 : Int) * 1099511627776 < ((818851930715 : Int)+1) * 314045132180083930060030498781933106096200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK)) = N3.frac (818851930715) 1099511627776 := root129_rdn_cert (818851930715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F02LogDown = N3.frac (818851930715) (1099511627776) := by simp only [q11EdgeS005G033082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (818851930715 : Int) * 1099511627776 = (818851930715 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK)) = q11EdgeS005G033082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F02LogUp_exact : rup (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK) = q11EdgeS005G033082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogArgument = N3.frac (233882440459068238787803780800948814071732289481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (314045132180083930060030498781933106096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (233882440459068238787803780800948814071732289481 : Int) * 1 * (314045132180083930060030498781933106096200000000 : Int) = (233882440459068238787803780800948814071732289481 : Int) * 39255641522510491257503812347741638262025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK) = N3.frac (233882440459068238787803780800948814071732289481) (314045132180083930060030498781933106096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (314045132180083930060030498781933106096200000000 : Nat) := by decide +kernel
  have hInt17 : ((818851930716 : Int)-1) * 314045132180083930060030498781933106096200000000 < (233882440459068238787803780800948814071732289481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (233882440459068238787803780800948814071732289481 : Int) * 1099511627776 ≤ (818851930716 : Int) * 314045132180083930060030498781933106096200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK)) = N3.frac (818851930716) 1099511627776 := root129_rup_cert (818851930716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F02LogUp = N3.frac (204712982679) (274877906944) := by simp only [q11EdgeS005G033082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (818851930716 : Int) * 274877906944 = (204712982679 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082F02LogArgument / pow2z q11EdgeS005G033082F02LogK)) = q11EdgeS005G033082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F02LogY_exact : logCoordinate q11EdgeS005G033082F02LogDown = q11EdgeS005G033082F02LogY := by
  have hBridge1 : q11EdgeS005G033082F02LogDown = N3.frac (818851930715) (1099511627776) := by simp only [q11EdgeS005G033082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((818851930715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280659697061 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082F02LogDown - (1 : Rat)) = N3.frac (-280659697061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((818851930715 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918363558491 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F02LogDown + (1 : Rat)) = N3.frac (1918363558491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-280659697061 : Int) * 1099511627776 * (1918363558491 : Int) = (-280659697061 : Int) * 1099511627776 * (1918363558491 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082F02LogDown - (1 : Rat)) / (q11EdgeS005G033082F02LogDown + (1 : Rat))) = N3.frac (-280659697061) (1918363558491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082F02LogDown = ((q11EdgeS005G033082F02LogDown - (1 : Rat)) / (q11EdgeS005G033082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082F02LogDown = N3.frac (-280659697061) (1918363558491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-280659697061 : Int) * 1918363558491 = (-280659697061 : Int) * 1918363558491 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082F02LogDown = q11EdgeS005G033082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082F02LogH0 : Rat := ((261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172 : Rat) / 259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385)
def q11EdgeS005G033082F02LogH1 : Rat := ((23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947 : Rat) / 70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585)
def q11EdgeS005G033082F02LogH2 : Rat := ((3897413934291322647153982618549086473759898073716785740446813885029552566112 : Rat) / 19188729688142817014453206043515922418701559987590841660073449143261046739785)
def q11EdgeS005G033082F02LogH3 : Rat := ((151499551872593599574798834455065265613609038144711 : Rat) / 1042832094861496154140209251372803152666917922883197)
def q11EdgeS005G033082F02LogH4 : Rat := ((4576692773110902976500820 : Rat) / 40481306168008776160167891)
def q11EdgeS005G033082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F02LogP1 : Rat := ((78769865554372292037721 : Rat) / 3680118742546252378197081)
def q11EdgeS005G033082F02LogP2 : Rat := ((6204691719453886514432354334486218454486873841 : Rat) / 13543273959240209794028691576270170813856076920561)
def q11EdgeS005G033082F02LogP3 : Rat := ((488742732547709684368276334222919676596602101605342046471712940156361 : Rat) / 49840856332838485751826509203937460827796259708028160156034932839639082441)
def q11EdgeS005G033082F02LogP4 : Rat := ((38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281 : Rat) / 183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721)
def q11EdgeS005G033082F02LogP5 : Rat := ((3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601 : Rat) / 675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401)
def q11EdgeS005G033082F02LogP6 : Rat := ((238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321 : Rat) / 2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481)
theorem q11EdgeS005G033082F02LogH6_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 6 0 = q11EdgeS005G033082F02LogH6 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082F02LogH5_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 5 1 = q11EdgeS005G033082F02LogH5 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78769865554372292037721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680118742546252378197081 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH6)) = q11EdgeS005G033082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 5 0 q11EdgeS005G033082F02LogH6 q11EdgeS005G033082F02LogH5 q11EdgeS005G033082F02LogH6_exact hBridge32
theorem q11EdgeS005G033082F02LogH4_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 4 2 = q11EdgeS005G033082F02LogH4 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH4 = N3.frac (4576692773110902976500820) (40481306168008776160167891) := by simp only [q11EdgeS005G033082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40481306168008776160167891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78769865554372292037721 : Int) * (1 : Int) * (40481306168008776160167891 : Int) = (78769865554372292037721 : Int) * 3680118742546252378197081 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH5) = N3.frac (78769865554372292037721) (40481306168008776160167891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40481306168008776160167891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40481306168008776160167891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40481306168008776160167891 + (78769865554372292037721 : Int) * 9) * (40481306168008776160167891 : Int) = (4576692773110902976500820 : Int) * 9 * 40481306168008776160167891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH5)) = N3.frac (4576692773110902976500820) (40481306168008776160167891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40481306168008776160167891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40481306168008776160167891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4576692773110902976500820 : Int) * 40481306168008776160167891 = (4576692773110902976500820 : Int) * 40481306168008776160167891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH5)) = q11EdgeS005G033082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 4 1 q11EdgeS005G033082F02LogH5 q11EdgeS005G033082F02LogH4 q11EdgeS005G033082F02LogH5_exact hBridge32
theorem q11EdgeS005G033082F02LogH3_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 3 3 = q11EdgeS005G033082F02LogH3 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH3 = N3.frac (151499551872593599574798834455065265613609038144711) (1042832094861496154140209251372803152666917922883197) := by simp only [q11EdgeS005G033082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F02LogH4 = N3.frac (4576692773110902976500820) (40481306168008776160167891) := by simp only [q11EdgeS005G033082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40481306168008776160167891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (148976013551642307734315607338971878952416846126171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78769865554372292037721 : Int) * (4576692773110902976500820 : Int) * (148976013551642307734315607338971878952416846126171 : Int) = (360505474421613120069032445156198094456027431220 : Int) * 3680118742546252378197081 * 40481306168008776160167891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH4) = N3.frac (360505474421613120069032445156198094456027431220) (148976013551642307734315607338971878952416846126171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (148976013551642307734315607338971878952416846126171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1042832094861496154140209251372803152666917922883197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 148976013551642307734315607338971878952416846126171 + (360505474421613120069032445156198094456027431220 : Int) * 7) * (1042832094861496154140209251372803152666917922883197 : Int) = (151499551872593599574798834455065265613609038144711 : Int) * 7 * 148976013551642307734315607338971878952416846126171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH4)) = N3.frac (151499551872593599574798834455065265613609038144711) (1042832094861496154140209251372803152666917922883197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1042832094861496154140209251372803152666917922883197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1042832094861496154140209251372803152666917922883197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (151499551872593599574798834455065265613609038144711 : Int) * 1042832094861496154140209251372803152666917922883197 = (151499551872593599574798834455065265613609038144711 : Int) * 1042832094861496154140209251372803152666917922883197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH4)) = q11EdgeS005G033082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 3 2 q11EdgeS005G033082F02LogH4 q11EdgeS005G033082F02LogH3 q11EdgeS005G033082F02LogH4_exact hBridge32
theorem q11EdgeS005G033082F02LogH2_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 2 4 = q11EdgeS005G033082F02LogH2 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH2 = N3.frac (3897413934291322647153982618549086473759898073716785740446813885029552566112) (19188729688142817014453206043515922418701559987590841660073449143261046739785) := by simp only [q11EdgeS005G033082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F02LogH3 = N3.frac (151499551872593599574798834455065265613609038144711) (1042832094861496154140209251372803152666917922883197) := by simp only [q11EdgeS005G033082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1042832094861496154140209251372803152666917922883197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3837745937628563402890641208703184483740311997518168332014689828652209347957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78769865554372292037721 : Int) * (151499551872593599574798834455065265613609038144711 : Int) * (3837745937628563402890641208703184483740311997518168332014689828652209347957 : Int) = (11933599332551848852668281969180398003917215239723481686424811275468643631 : Int) * 3680118742546252378197081 * 1042832094861496154140209251372803152666917922883197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH3) = N3.frac (11933599332551848852668281969180398003917215239723481686424811275468643631) (3837745937628563402890641208703184483740311997518168332014689828652209347957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3837745937628563402890641208703184483740311997518168332014689828652209347957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19188729688142817014453206043515922418701559987590841660073449143261046739785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3837745937628563402890641208703184483740311997518168332014689828652209347957 + (11933599332551848852668281969180398003917215239723481686424811275468643631 : Int) * 5) * (19188729688142817014453206043515922418701559987590841660073449143261046739785 : Int) = (3897413934291322647153982618549086473759898073716785740446813885029552566112 : Int) * 5 * 3837745937628563402890641208703184483740311997518168332014689828652209347957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH3)) = N3.frac (3897413934291322647153982618549086473759898073716785740446813885029552566112) (19188729688142817014453206043515922418701559987590841660073449143261046739785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19188729688142817014453206043515922418701559987590841660073449143261046739785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19188729688142817014453206043515922418701559987590841660073449143261046739785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3897413934291322647153982618549086473759898073716785740446813885029552566112 : Int) * 19188729688142817014453206043515922418701559987590841660073449143261046739785 = (3897413934291322647153982618549086473759898073716785740446813885029552566112 : Int) * 19188729688142817014453206043515922418701559987590841660073449143261046739785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH3)) = q11EdgeS005G033082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 2 3 q11EdgeS005G033082F02LogH3 q11EdgeS005G033082F02LogH2 q11EdgeS005G033082F02LogH3_exact hBridge32
theorem q11EdgeS005G033082F02LogH1_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 1 5 = q11EdgeS005G033082F02LogH1 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH1 = N3.frac (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947) (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585) := by simp only [q11EdgeS005G033082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F02LogH2 = N3.frac (3897413934291322647153982618549086473759898073716785740446813885029552566112) (19188729688142817014453206043515922418701559987590841660073449143261046739785) := by simp only [q11EdgeS005G033082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19188729688142817014453206043515922418701559987590841660073449143261046739785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78769865554372292037721 : Int) * (3897413934291322647153982618549086473759898073716785740446813885029552566112 : Int) * (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) = (306998771613864651360594127705121640157907374999193904698377154446991569099697625247190721050310752 : Int) * 3680118742546252378197081 * 19188729688142817014453206043515922418701559987590841660073449143261046739785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH2) = N3.frac (306998771613864651360594127705121640157907374999193904698377154446991569099697625247190721050310752) (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 + (306998771613864651360594127705121640157907374999193904698377154446991569099697625247190721050310752 : Int) * 3) * (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) = (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947 : Int) * 3 * 70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH2)) = N3.frac (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947) (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947 : Int) * 70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 = (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947 : Int) * 70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH2)) = q11EdgeS005G033082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 1 4 q11EdgeS005G033082F02LogH2 q11EdgeS005G033082F02LogH1 q11EdgeS005G033082F02LogH2_exact hBridge32
theorem q11EdgeS005G033082F02LogH0_exact : hsum (q11EdgeS005G033082F02LogY ^ 2) 0 6 = q11EdgeS005G033082F02LogH0 := by
  have hBridge1 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge8 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F02LogH0 = N3.frac (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172) (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385) := by simp only [q11EdgeS005G033082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F02LogH1 = N3.frac (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947) (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585) := by simp only [q11EdgeS005G033082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78769865554372292037721 : Int) * (23845933361943226416125485686426259093325100247436441952205698214596925242432404437730435324801499947 : Int) * (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) = (1878340964938788816101862785107520464476228535732197773216002856397318232327049214338145617211230739586298876543105903500787 : Int) * 3680118742546252378197081 * 70616803770988085294294674676163412359501578617311744142521963180449801019998120437449733811253567585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH1) = N3.frac (1878340964938788816101862785107520464476228535732197773216002856397318232327049214338145617211230739586298876543105903500787) (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 + (1878340964938788816101862785107520464476228535732197773216002856397318232327049214338145617211230739586298876543105903500787 : Int) * 1) * (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) = (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172 : Int) * 1 * 259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH1)) = N3.frac (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172) (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172 : Int) * 259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 = (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172 : Int) * 259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F02LogY ^ 2) * q11EdgeS005G033082F02LogH1)) = q11EdgeS005G033082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 0 5 q11EdgeS005G033082F02LogH1 q11EdgeS005G033082F02LogH0 q11EdgeS005G033082F02LogH1_exact hBridge32
theorem q11EdgeS005G033082F02LogP0_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F02LogP0 := by
  have hBridge1 : q11EdgeS005G033082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082F02LogP1_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F02LogP1 := by
  have hBridge1 : q11EdgeS005G033082F02LogP1 = N3.frac (78769865554372292037721) (3680118742546252378197081) := by simp only [q11EdgeS005G033082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge10 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (78769865554372292037721 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1 * 3680118742546252378197081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogP0 * (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78769865554372292037721 : Int) * 3680118742546252378197081 = (78769865554372292037721 : Int) * 3680118742546252378197081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F02LogP0 * (q11EdgeS005G033082F02LogY ^ 2)) = q11EdgeS005G033082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 0 q11EdgeS005G033082F02LogP0 q11EdgeS005G033082F02LogP1 q11EdgeS005G033082F02LogP0_exact hBridge19
theorem q11EdgeS005G033082F02LogP2_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F02LogP2 := by
  have hBridge1 : q11EdgeS005G033082F02LogP2 = N3.frac (6204691719453886514432354334486218454486873841) (13543273959240209794028691576270170813856076920561) := by simp only [q11EdgeS005G033082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F02LogP1 = N3.frac (78769865554372292037721) (3680118742546252378197081) := by simp only [q11EdgeS005G033082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge10 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge9.trans hBridge8
  have hInt11 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13543273959240209794028691576270170813856076920561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78769865554372292037721 : Int) * (78769865554372292037721 : Int) * (13543273959240209794028691576270170813856076920561 : Int) = (6204691719453886514432354334486218454486873841 : Int) * 3680118742546252378197081 * 3680118742546252378197081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogP1 * (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (6204691719453886514432354334486218454486873841) (13543273959240209794028691576270170813856076920561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13543273959240209794028691576270170813856076920561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13543273959240209794028691576270170813856076920561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6204691719453886514432354334486218454486873841 : Int) * 13543273959240209794028691576270170813856076920561 = (6204691719453886514432354334486218454486873841 : Int) * 13543273959240209794028691576270170813856076920561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F02LogP1 * (q11EdgeS005G033082F02LogY ^ 2)) = q11EdgeS005G033082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 1 q11EdgeS005G033082F02LogP1 q11EdgeS005G033082F02LogP2 q11EdgeS005G033082F02LogP1_exact hBridge19
theorem q11EdgeS005G033082F02LogP3_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F02LogP3 := by
  have hBridge1 : q11EdgeS005G033082F02LogP3 = N3.frac (488742732547709684368276334222919676596602101605342046471712940156361) (49840856332838485751826509203937460827796259708028160156034932839639082441) := by simp only [q11EdgeS005G033082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F02LogP2 = N3.frac (6204691719453886514432354334486218454486873841) (13543273959240209794028691576270170813856076920561) := by simp only [q11EdgeS005G033082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge10 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge9.trans hBridge8
  have hInt11 : (13543273959240209794028691576270170813856076920561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49840856332838485751826509203937460827796259708028160156034932839639082441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6204691719453886514432354334486218454486873841 : Int) * (78769865554372292037721 : Int) * (49840856332838485751826509203937460827796259708028160156034932839639082441 : Int) = (488742732547709684368276334222919676596602101605342046471712940156361 : Int) * 13543273959240209794028691576270170813856076920561 * 3680118742546252378197081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogP2 * (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (488742732547709684368276334222919676596602101605342046471712940156361) (49840856332838485751826509203937460827796259708028160156034932839639082441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49840856332838485751826509203937460827796259708028160156034932839639082441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49840856332838485751826509203937460827796259708028160156034932839639082441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (488742732547709684368276334222919676596602101605342046471712940156361 : Int) * 49840856332838485751826509203937460827796259708028160156034932839639082441 = (488742732547709684368276334222919676596602101605342046471712940156361 : Int) * 49840856332838485751826509203937460827796259708028160156034932839639082441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F02LogP2 * (q11EdgeS005G033082F02LogY ^ 2)) = q11EdgeS005G033082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 2 q11EdgeS005G033082F02LogP2 q11EdgeS005G033082F02LogP3 q11EdgeS005G033082F02LogP2_exact hBridge19
theorem q11EdgeS005G033082F02LogP4_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F02LogP4 := by
  have hBridge1 : q11EdgeS005G033082F02LogP4 = N3.frac (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281) (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721) := by simp only [q11EdgeS005G033082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F02LogP3 = N3.frac (488742732547709684368276334222919676596602101605342046471712940156361) (49840856332838485751826509203937460827796259708028160156034932839639082441) := by simp only [q11EdgeS005G033082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge10 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge9.trans hBridge8
  have hInt11 : (49840856332838485751826509203937460827796259708028160156034932839639082441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (488742732547709684368276334222919676596602101605342046471712940156361 : Int) * (78769865554372292037721 : Int) * (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 : Int) = (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281 : Int) * 49840856332838485751826509203937460827796259708028160156034932839639082441 * 3680118742546252378197081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogP3 * (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281) (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281 : Int) * 183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 = (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281 : Int) * 183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F02LogP3 * (q11EdgeS005G033082F02LogY ^ 2)) = q11EdgeS005G033082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 3 q11EdgeS005G033082F02LogP3 q11EdgeS005G033082F02LogP4 q11EdgeS005G033082F02LogP3_exact hBridge19
theorem q11EdgeS005G033082F02LogP5_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F02LogP5 := by
  have hBridge1 : q11EdgeS005G033082F02LogP5 = N3.frac (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601) (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401) := by simp only [q11EdgeS005G033082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F02LogP4 = N3.frac (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281) (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721) := by simp only [q11EdgeS005G033082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge10 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge9.trans hBridge8
  have hInt11 : (183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38498199333459626756134418817704343327931778652148895879271332236018757996765169765050093281 : Int) * (78769865554372292037721 : Int) * (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 : Int) = (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601 : Int) * 183420269535033987777388765392632239894809295109900634136420683585583898753241871266103204704554721 * 3680118742546252378197081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogP4 * (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601) (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601 : Int) * 675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 = (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601 : Int) * 675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F02LogP4 * (q11EdgeS005G033082F02LogY ^ 2)) = q11EdgeS005G033082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 4 q11EdgeS005G033082F02LogP4 q11EdgeS005G033082F02LogP5 q11EdgeS005G033082F02LogP4_exact hBridge19
theorem q11EdgeS005G033082F02LogP6_exact : (q11EdgeS005G033082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F02LogP6 := by
  have hBridge1 : q11EdgeS005G033082F02LogP6 = N3.frac (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321) (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481) := by simp only [q11EdgeS005G033082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F02LogP5 = N3.frac (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601) (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401) := by simp only [q11EdgeS005G033082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge10 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge9.trans hBridge8
  have hInt11 : (675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3032497985582039786346172243444224134781670334922723774010627895000057947910060608029976884797677740709224620652601 : Int) * (78769865554372292037721 : Int) * (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 : Int) = (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321 : Int) * 675008371678763962469629239616122475821692815444105675224122645890041168508486539659737740677960809110959671463754886969401 * 3680118742546252378197081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F02LogP5 * (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321) (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321 : Int) * 2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 = (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321 : Int) * 2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F02LogP5 * (q11EdgeS005G033082F02LogY ^ 2)) = q11EdgeS005G033082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02LogY ^ 2) 5 q11EdgeS005G033082F02LogP5 q11EdgeS005G033082F02LogP6 q11EdgeS005G033082F02LogP5_exact hBridge19
def q11EdgeS005G033082F02LogPositive : QI := ⟨((981162082337 : Rat) / 549755813888), ((1962324164739 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F02LogPositive_exact : logPos q11EdgeS005G033082F02LogArgument q11EdgeS005G033082F02LogK = q11EdgeS005G033082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082F02LogArgument q11EdgeS005G033082F02LogK q11EdgeS005G033082F02LogDown q11EdgeS005G033082F02LogUp q11EdgeS005G033082F02LogY q11EdgeS005G033082F02LogH0 q11EdgeS005G033082F02LogP6 q11EdgeS005G033082F02LogPositive
    q11EdgeS005G033082F02LogDown_exact q11EdgeS005G033082F02LogUp_exact q11EdgeS005G033082F02LogY_exact q11EdgeS005G033082F02LogH0_exact q11EdgeS005G033082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F02LogDown = N3.frac (818851930715) (1099511627776) := by simp only [q11EdgeS005G033082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F02LogUp = N3.frac (204712982679) (274877906944) := by simp only [q11EdgeS005G033082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F02LogY = N3.frac (-280659697061) (1918363558491) := by simp only [q11EdgeS005G033082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082F02LogH0 = N3.frac (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172) (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385) := by simp only [q11EdgeS005G033082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F02LogP6 = N3.frac (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321) (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481) := by simp only [q11EdgeS005G033082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (818851930715 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918363558491 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-280659697061 : Int) * 1 < (0 : Int) * 1918363558491 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082F02LogY) = N3.frac (280659697061) (1918363558491) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280659697061) (1918363558491))
  have hInt18 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-280659697061 : Int) * (261756564061262914366909120037314673655827962481712882734503221524063168108094366983337175778226142247305772390088737386720172 : Int) * (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) = (-73464517973162289391290698232590821324174753327250411420646691445272143483045681539543972188736256003079531822438922953864868277897814492 : Int) * 1918363558491 * 259878223096324125550807257252207153191351733945980684961287218667665849875767317768999030161014911507719473513545631483219385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0) = N3.frac (-73464517973162289391290698232590821324174753327250411420646691445272143483045681539543972188736256003079531822438922953864868277897814492) (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-73464517973162289391290698232590821324174753327250411420646691445272143483045681539543972188736256003079531822438922953864868277897814492 : Int) * (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) = (-146929035946324578782581396465181642648349506654500822841293382890544286966091363079087944377472512006159063644877845907729736555795628984 : Int) * 1 * 498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) = N3.frac (-146929035946324578782581396465181642648349506654500822841293382890544286966091363079087944377472512006159063644877845907729736555795628984) (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4765427940894150153144304914836495974566339613484680290325287024617330980386648915519809697022131187863715729002717447913469216710017446655416125093825623972171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (280659697061 : Int) * (238869458618202079262004037788906604932214447711958818858725076039170621538824865779353290154240914476977951089289353220170614047128762321 : Int) * (4765427940894150153144304914836495974566339613484680290325287024617330980386648915519809697022131187863715729002717447913469216710017446655416125093825623972171 : Int) = (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * 1918363558491 * 2484110959990646190011131162001061414044969290012232586900131692581582244239593730646841851274643447375091242398145913849756091441446786364394518481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) = N3.frac (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581) (4765427940894150153144304914836495974566339613484680290325287024617330980386648915519809697022131187863715729002717447913469216710017446655416125093825623972171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1918363558491 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-280659697061 : Int) * (-280659697061 : Int) * (3680118742546252378197081 : Int) = (78769865554372292037721 : Int) * 1918363558491 * 1918363558491 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) = N3.frac (78769865554372292037721) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082F02LogY ^ 2) = (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogY) := pow_two q11EdgeS005G033082F02LogY
  have hBridge39 : (q11EdgeS005G033082F02LogY ^ 2) = N3.frac (78769865554372292037721) (3680118742546252378197081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3680118742546252378197081 - (78769865554372292037721 : Int) * 1) * (3680118742546252378197081 : Int) = (3601348876991880086159360 : Int) * 1 * 3680118742546252378197081 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2)) = N3.frac (3601348876991880086159360) (3680118742546252378197081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4765427940894150153144304914836495974566339613484680290325287024617330980386648915519809697022131187863715729002717447913469216710017446655416125093825623972171 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3680118742546252378197081 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4663427939135086354585492424365341362827068854444260632550093578326521405038620261180925897466893873739535649489627910753306221982218995416831219829757978869760 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3601348876991880086159360 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * 3680118742546252378197081 * (4663427939135086354585492424365341362827068854444260632550093578326521405038620261180925897466893873739535649489627910753306221982218995416831219829757978869760 : Int) = (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * 4765427940894150153144304914836495974566339613484680290325287024617330980386648915519809697022131187863715729002717447913469216710017446655416125093825623972171 * (3601348876991880086159360 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))) = N3.frac (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581) (4663427939135086354585492424365341362827068854444260632550093578326521405038620261180925897466893873739535649489627910753306221982218995416831219829757978869760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4663427939135086354585492424365341362827068854444260632550093578326521405038620261180925897466893873739535649489627910753306221982218995416831219829757978869760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * (2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 : Int) = (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * 1 * 4663427939135086354585492424365341362827068854444260632550093578326521405038620261180925897466893873739535649489627910753306221982218995416831219829757978869760 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2)))) = N3.frac (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581) (2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G033082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G033082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G033082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G033082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((204712982679 : Int) * 1099511627776 - (818851930715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082F02LogUp - q11EdgeS005G033082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (818851930715 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (818851930715 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (818851930715 : Int) = (1 : Int) * 1099511627776 * (818851930715 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F02LogUp - q11EdgeS005G033082F02LogDown) / q11EdgeS005G033082F02LogDown) = N3.frac (1) (818851930715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (25648853665242974950220208334009377495548878699443433479025514680795867727712411436495092436067916305567446072192953509143184220902204474792571709063668883783680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-146929035946324578782581396465181642648349506654500822841293382890544286966091363079087944377472512006159063644877845907729736555795628984 : Int) * 2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 - (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * 498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035) * (25648853665242974950220208334009377495548878699443433479025514680795867727712411436495092436067916305567446072192953509143184220902204474792571709063668883783680 : Int) = (-7559181695063102799730221901967400537631580765526507349703867606229388618065460123066465574055532159847176856693756902671690760314747837545461535374383387322823 : Int) * 498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 * 2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) = N3.frac (-7559181695063102799730221901967400537631580765526507349703867606229388618065460123066465574055532159847176856693756902671690760314747837545461535374383387322823) (25648853665242974950220208334009377495548878699443433479025514680795867727712411436495092436067916305567446072192953509143184220902204474792571709063668883783680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25648853665242974950220208334009377495548878699443433479025514680795867727712411436495092436067916305567446072192953509143184220902204474792571709063668883783680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2446065298580453391096134980584085225634467954582541797545005291061007282992592948579320186239997511440987212390227652468031332102032134513146563440672768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7559181695063102799730221901967400537631580765526507349703867606229388618065460123066465574055532159847176856693756902671690760314747837545461535374383387322823 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 25648853665242974950220208334009377495548878699443433479025514680795867727712411436495092436067916305567446072192953509143184220902204474792571709063668883783680) * (2446065298580453391096134980584085225634467954582541797545005291061007282992592948579320186239997511440987212390227652468031332102032134513146563440672768000000000000000000000 : Int) = (4365550051966691914583645619982318683602635536221634233248736196155812720109261686265878145775055809740190585820806393766312631007639036779522500084570867728885964919821084393 : Int) * 25648853665242974950220208334009377495548878699443433479025514680795867727712411436495092436067916305567446072192953509143184220902204474792571709063668883783680 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogK : Rat) * L2.lo)) = N3.frac (4365550051966691914583645619982318683602635536221634233248736196155812720109261686265878145775055809740190585820806393766312631007639036779522500084570867728885964919821084393) (2446065298580453391096134980584085225634467954582541797545005291061007282992592948579320186239997511440987212390227652468031332102032134513146563440672768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (8549617888414324983406736111336459165182959566481144493008504893598622575904137145498364145355972101855815357397651169714394740300734824930857236354556294594560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-146929035946324578782581396465181642648349506654500822841293382890544286966091363079087944377472512006159063644877845907729736555795628984 : Int) * 2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 + (67041029892909671226154363693593324006697315334725786687797153597837816410777668479567280083182889021520241011496424836545709373201509609871731238581 : Int) * 498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035) * (8549617888414324983406736111336459165182959566481144493008504893598622575904137145498364145355972101855815357397651169714394740300734824930857236354556294594560 : Int) = (-2519727231196066714028736378330668178790842545793055470779966766365950412971009387343118955835017332672384432740103866806256471303580743778342774652401766691347 : Int) * 498540912833382333753180465440011781060046279379034587969088557379219503688594781984455354622812402340062195225622420302656461761432548035 * 2331713969567543177292746212182670681413534427222130316275046789163260702519310130590462948733446936869767824744813955376653110991109497708415609914878989434880 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) = N3.frac (-2519727231196066714028736378330668178790842545793055470779966766365950412971009387343118955835017332672384432740103866806256471303580743778342774652401766691347) (8549617888414324983406736111336459165182959566481144493008504893598622575904137145498364145355972101855815357397651169714394740300734824930857236354556294594560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8549617888414324983406736111336459165182959566481144493008504893598622575904137145498364145355972101855815357397651169714394740300734824930857236354556294594560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (818851930715 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1221373984059189283343819444476637023597565652354449213286929270514088939414876735071194877907996014550830765342521595673484962900104974990122462336365184942080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2519727231196066714028736378330668178790842545793055470779966766365950412971009387343118955835017332672384432740103866806256471303580743778342774652401766691347 : Int) * 818851930715 + (1 : Int) * 8549617888414324983406736111336459165182959566481144493008504893598622575904137145498364145355972101855815357397651169714394740300734824930857236354556294594560) * (1221373984059189283343819444476637023597565652354449213286929270514088939414876735071194877907996014550830765342521595673484962900104974990122462336365184942080 : Int) = (-359961033026517961784833455032117981566112111533772690624517878780699588177640466999990997269095569030775659667633878072269008817709535813645600729751027458709 : Int) * 8549617888414324983406736111336459165182959566481144493008504893598622575904137145498364145355972101855815357397651169714394740300734824930857236354556294594560 * 818851930715 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogUp - q11EdgeS005G033082F02LogDown) / q11EdgeS005G033082F02LogDown)) = N3.frac (-359961033026517961784833455032117981566112111533772690624517878780699588177640466999990997269095569030775659667633878072269008817709535813645600729751027458709) (1221373984059189283343819444476637023597565652354449213286929270514088939414876735071194877907996014550830765342521595673484962900104974990122462336365184942080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1221373984059189283343819444476637023597565652354449213286929270514088939414876735071194877907996014550830765342521595673484962900104974990122462336365184942080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (116479299932402542433149284789718344077831807361073418930714537669571775380599664218062866011428452925761295828106078688953872957239625453006979211460608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-359961033026517961784833455032117981566112111533772690624517878780699588177640466999990997269095569030775659667633878072269008817709535813645600729751027458709 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1221373984059189283343819444476637023597565652354449213286929270514088939414876735071194877907996014550830765342521595673484962900104974990122462336365184942080) * (116479299932402542433149284789718344077831807361073418930714537669571775380599664218062866011428452925761295828106078688953872957239625453006979211460608000000000000000000000 : Int) = (207883335814777941988037989495933395609933120403338261362284282703108117034480588456509620395977890614335532952072634304454414036496877907741997687926102802236443522520765307 : Int) * 1221373984059189283343819444476637023597565652354449213286929270514088939414876735071194877907996014550830765342521595673484962900104974990122462336365184942080 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogUp - q11EdgeS005G033082F02LogDown) / q11EdgeS005G033082F02LogDown)) + ((q11EdgeS005G033082F02LogK : Rat) * L2.hi)) = N3.frac (207883335814777941988037989495933395609933120403338261362284282703108117034480588456509620395977890614335532952072634304454414036496877907741997687926102802236443522520765307) (116479299932402542433149284789718344077831807361073418930714537669571775380599664218062866011428452925761295828106078688953872957239625453006979211460608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2446065298580453391096134980584085225634467954582541797545005291061007282992592948579320186239997511440987212390227652468031332102032134513146563440672768000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1962324164674 : Int) * 2446065298580453391096134980584085225634467954582541797545005291061007282992592948579320186239997511440987212390227652468031332102032134513146563440672768000000000000000000000 ≤ (4365550051966691914583645619982318683602635536221634233248736196155812720109261686265878145775055809740190585820806393766312631007639036779522500084570867728885964919821084393 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4365550051966691914583645619982318683602635536221634233248736196155812720109261686265878145775055809740190585820806393766312631007639036779522500084570867728885964919821084393 : Int) * 1099511627776 < ((1962324164674 : Int)+1) * 2446065298580453391096134980584085225634467954582541797545005291061007282992592948579320186239997511440987212390227652468031332102032134513146563440672768000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogK : Rat) * L2.lo))) = N3.frac (1962324164674) 1099511627776 := root129_rdn_cert (1962324164674 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (116479299932402542433149284789718344077831807361073418930714537669571775380599664218062866011428452925761295828106078688953872957239625453006979211460608000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1962324164739 : Int)-1) * 116479299932402542433149284789718344077831807361073418930714537669571775380599664218062866011428452925761295828106078688953872957239625453006979211460608000000000000000000000 < (207883335814777941988037989495933395609933120403338261362284282703108117034480588456509620395977890614335532952072634304454414036496877907741997687926102802236443522520765307 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (207883335814777941988037989495933395609933120403338261362284282703108117034480588456509620395977890614335532952072634304454414036496877907741997687926102802236443522520765307 : Int) * 1099511627776 ≤ (1962324164739 : Int) * 116479299932402542433149284789718344077831807361073418930714537669571775380599664218062866011428452925761295828106078688953872957239625453006979211460608000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogUp - q11EdgeS005G033082F02LogDown) / q11EdgeS005G033082F02LogDown)) + ((q11EdgeS005G033082F02LogK : Rat) * L2.hi))) = N3.frac (1962324164739) 1099511627776 := root129_rup_cert (1962324164739 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082F02LogPositive.lo = N3.frac (981162082337) (549755813888) := by simp only [q11EdgeS005G033082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082F02LogPositive.hi = N3.frac (1962324164739) (1099511627776) := by simp only [q11EdgeS005G033082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1962324164674 : Int) * 549755813888 = (981162082337 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogK : Rat) * L2.lo))) = q11EdgeS005G033082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1962324164739 : Int) * 1099511627776 = (1962324164739 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082F02LogY * q11EdgeS005G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F02LogY) * q11EdgeS005G033082F02LogP6) / ((1 : Rat) - (q11EdgeS005G033082F02LogY ^ 2))))) + ((q11EdgeS005G033082F02LogUp - q11EdgeS005G033082F02LogDown) / q11EdgeS005G033082F02LogDown)) + ((q11EdgeS005G033082F02LogK : Rat) * L2.hi))) = q11EdgeS005G033082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082F02LogValue : QI := ⟨((981162082337 : Rat) / 549755813888), ((1962324164739 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F02LogValue_exact : logI q11EdgeS005G033082F02LogArgument = q11EdgeS005G033082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082F02LogArgument q11EdgeS005G033082F02LogK q11EdgeS005G033082F02LogPositive q11EdgeS005G033082F02LogValue q11EdgeS005G033082F02LogK_exact q11EdgeS005G033082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F02LogArgument = N3.frac (233882440459068238787803780800948814071732289481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (233882440459068238787803780800948814071732289481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F02LogPositive.lo = N3.frac (981162082337) (549755813888) := by simp only [q11EdgeS005G033082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082F02LogPositive.hi = N3.frac (1962324164739) (1099511627776) := by simp only [q11EdgeS005G033082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082F02LogValue.lo = N3.frac (981162082337) (549755813888) := by simp only [q11EdgeS005G033082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082F02LogValue.hi = N3.frac (1962324164739) (1099511627776) := by simp only [q11EdgeS005G033082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (981162082337 : Int) * 549755813888 = (981162082337 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F02LogPositive.lo = q11EdgeS005G033082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1962324164739 : Int) * 1099511627776 = (1962324164739 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082F02LogPositive.hi = q11EdgeS005G033082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082F02AtanMagnitude : Rat := ((478349731602741014633309 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082F02AtanReduced : Rat := ((71161609977950000000000 : Rat) / 478349731602741014633309)
def q11EdgeS005G033082F02AtanRatio : Rat := ((-193703291690941014633309 : Rat) / 1984560536388914058533236)
def q11EdgeS005G033082F02AtanDown : Rat := ((-107317976775 : Rat) / 1099511627776)
def q11EdgeS005G033082F02AtanUp : Rat := ((-53658988387 : Rat) / 549755813888)
def q11EdgeS005G033082F02AtanIndex : Nat := 1
theorem q11EdgeS005G033082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082F02AtanArgument = q11EdgeS005G033082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082F02AtanArgument = N3.frac (478349731602741014633309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 71161609977950000000000 ≤ (478349731602741014633309 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G033082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082F02AtanMagnitude = N3.frac (478349731602741014633309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (478349731602741014633309 : Int) * 71161609977950000000000 = (478349731602741014633309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082F02AtanArgument = q11EdgeS005G033082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082F02AtanMagnitude = q11EdgeS005G033082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G033082F02AtanMagnitude = N3.frac (478349731602741014633309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (478349731602741014633309 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (478349731602741014633309 : Int) = (71161609977950000000000 : Int) * 1 * (478349731602741014633309 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082F02AtanMagnitude) = N3.frac (71161609977950000000000) (478349731602741014633309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082F02AtanReduced = N3.frac (71161609977950000000000) (478349731602741014633309) := by simp only [q11EdgeS005G033082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 478349731602741014633309 = (71161609977950000000000 : Int) * 478349731602741014633309 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082F02AtanMagnitude) = q11EdgeS005G033082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082F02AtanIndex_exact : atIdx q11EdgeS005G033082F02AtanReduced = q11EdgeS005G033082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G033082F02AtanReduced = N3.frac (71161609977950000000000) (478349731602741014633309) := by simp only [q11EdgeS005G033082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (478349731602741014633309 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 478349731602741014633309 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (478349731602741014633309 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (71161609977950000000000 : Int) * 8 < (3 : Int) * 478349731602741014633309 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082F02AtanIndex]
theorem q11EdgeS005G033082F02AtanRatio_exact : (q11EdgeS005G033082F02AtanReduced - (q11EdgeS005G033082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082F02AtanReduced * ((q11EdgeS005G033082F02AtanIndex : Rat) / 4)) = q11EdgeS005G033082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G033082F02AtanReduced = N3.frac (71161609977950000000000) (478349731602741014633309) := by simp only [q11EdgeS005G033082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1913398926410964058533236 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 4 - (1 : Int) * 478349731602741014633309) * (1913398926410964058533236 : Int) = (-193703291690941014633309 : Int) * 478349731602741014633309 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082F02AtanReduced - ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-193703291690941014633309) (1913398926410964058533236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (478349731602741014633309 : Int) = (17790402494487500000000 : Int) * 478349731602741014633309 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F02AtanReduced * ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (17790402494487500000000) (478349731602741014633309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 478349731602741014633309 + (17790402494487500000000 : Int) * 1) * (478349731602741014633309 : Int) = (496140134097228514633309 : Int) * 1 * 478349731602741014633309 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082F02AtanReduced * ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (496140134097228514633309) (478349731602741014633309) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1913398926410964058533236 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (478349731602741014633309 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1984560536388914058533236 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (496140134097228514633309 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-193703291690941014633309 : Int) * 478349731602741014633309 * (1984560536388914058533236 : Int) = (-193703291690941014633309 : Int) * 1913398926410964058533236 * (496140134097228514633309 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082F02AtanReduced - ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F02AtanReduced * ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-193703291690941014633309) (1984560536388914058533236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082F02AtanRatio = N3.frac (-193703291690941014633309) (1984560536388914058533236) := by simp only [q11EdgeS005G033082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1984560536388914058533236 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1984560536388914058533236 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-193703291690941014633309 : Int) * 1984560536388914058533236 = (-193703291690941014633309 : Int) * 1984560536388914058533236 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082F02AtanReduced - ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F02AtanReduced * ((q11EdgeS005G033082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082F02AtanDown_exact : rdn q11EdgeS005G033082F02AtanRatio = q11EdgeS005G033082F02AtanDown := by
  have hBridge1 : q11EdgeS005G033082F02AtanRatio = N3.frac (-193703291690941014633309) (1984560536388914058533236) := by simp only [q11EdgeS005G033082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1984560536388914058533236 : Nat) := by decide +kernel
  have hInt3 : (-107317976775 : Int) * 1984560536388914058533236 ≤ (-193703291690941014633309 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-193703291690941014633309 : Int) * 1099511627776 < ((-107317976775 : Int)+1) * 1984560536388914058533236 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082F02AtanRatio) = N3.frac (-107317976775) 1099511627776 := root129_rdn_cert (-107317976775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-107317976775 : Int) * 1099511627776 = (-107317976775 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082F02AtanRatio) = q11EdgeS005G033082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082F02AtanUp_exact : rup q11EdgeS005G033082F02AtanRatio = q11EdgeS005G033082F02AtanUp := by
  have hBridge1 : q11EdgeS005G033082F02AtanRatio = N3.frac (-193703291690941014633309) (1984560536388914058533236) := by simp only [q11EdgeS005G033082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1984560536388914058533236 : Nat) := by decide +kernel
  have hInt3 : ((-107317976774 : Int)-1) * 1984560536388914058533236 < (-193703291690941014633309 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-193703291690941014633309 : Int) * 1099511627776 ≤ (-107317976774 : Int) * 1984560536388914058533236 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082F02AtanRatio) = N3.frac (-107317976774) 1099511627776 := root129_rup_cert (-107317976774 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F02AtanUp = N3.frac (-53658988387) (549755813888) := by simp only [q11EdgeS005G033082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-107317976774 : Int) * 549755813888 = (-53658988387 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082F02AtanRatio) = q11EdgeS005G033082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082F02AtanH0 : Rat := ((198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G033082F02AtanH1 : Rat := ((163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G033082F02AtanH2 : Rat := ((135128252063343214808562605847903124820937893338924746412458131412205000877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G033082F02AtanH3 : Rat := ((15958324291656312622996972175791484667890201427111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G033082F02AtanH4 : Rat := ((13194529682509205967162311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F02AtanP1 : Rat := ((11517148139079439400625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082F02AtanP2 : Rat := ((132644701257500994011149298992121659250390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082F02AtanP3 : Rat := ((1527688674246575748530136356887855958376551582949728393047119140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082F02AtanP4 : Rat := ((17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082F02AtanP5 : Rat := ((202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082F02AtanP6 : Rat := ((2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082F02AtanH6_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 6 0 = q11EdgeS005G033082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082F02AtanH5_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 5 1 = q11EdgeS005G033082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11517148139079439400625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH6)) = q11EdgeS005G033082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F02AtanDown ^ 2) 5 0 q11EdgeS005G033082F02AtanH6 q11EdgeS005G033082F02AtanH5 q11EdgeS005G033082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c0fe917dbca6d2b : q11EdgeS005G033082F02AtanH4 = N3.frac (13194529682509205967162311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanH4_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 4 2 = q11EdgeS005G033082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH4 = N3.frac (13194529682509205967162311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c0fe917dbca6d2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11517148139079439400625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11517148139079439400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH5) = N3.frac (-11517148139079439400625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11517148139079439400625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194529682509205967162311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH5)) = N3.frac (13194529682509205967162311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194529682509205967162311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194529682509205967162311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH5)) = q11EdgeS005G033082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F02AtanDown ^ 2) 4 1 q11EdgeS005G033082F02AtanH5 q11EdgeS005G033082F02AtanH4 q11EdgeS005G033082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d0ac7ad968fb358 : q11EdgeS005G033082F02AtanH3 = N3.frac (15958324291656312622996972175791484667890201427111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanH3_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 3 3 = q11EdgeS005G033082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH3 = N3.frac (15958324291656312622996972175791484667890201427111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d0ac7ad968fb358
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F02AtanH4 = N3.frac (13194529682509205967162311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c0fe917dbca6d2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11517148139079439400625 : Int) * (13194529682509205967162311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16884816997659925320508712012518364046436649375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH4) = N3.frac (-16884816997659925320508712012518364046436649375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16884816997659925320508712012518364046436649375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15958324291656312622996972175791484667890201427111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH4)) = N3.frac (15958324291656312622996972175791484667890201427111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15958324291656312622996972175791484667890201427111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15958324291656312622996972175791484667890201427111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH4)) = q11EdgeS005G033082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F02AtanDown ^ 2) 3 2 q11EdgeS005G033082F02AtanH4 q11EdgeS005G033082F02AtanH3 q11EdgeS005G033082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0ca9d4f67712ac8 : q11EdgeS005G033082F02AtanH2 = N3.frac (135128252063343214808562605847903124820937893338924746412458131412205000877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanH2_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 2 4 = q11EdgeS005G033082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH2 = N3.frac (135128252063343214808562605847903124820937893338924746412458131412205000877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0ca9d4f67712ac8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F02AtanH3 = N3.frac (15958324291656312622996972175791484667890201427111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d0ac7ad968fb358
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11517148139079439400625 : Int) * (15958324291656312622996972175791484667890201427111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-183794384918475713870260341860320179555673344099582672581109217465344375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH3) = N3.frac (-183794384918475713870260341860320179555673344099582672581109217465344375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-183794384918475713870260341860320179555673344099582672581109217465344375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135128252063343214808562605847903124820937893338924746412458131412205000877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH3)) = N3.frac (135128252063343214808562605847903124820937893338924746412458131412205000877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135128252063343214808562605847903124820937893338924746412458131412205000877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135128252063343214808562605847903124820937893338924746412458131412205000877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH3)) = q11EdgeS005G033082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F02AtanDown ^ 2) 2 3 q11EdgeS005G033082F02AtanH3 q11EdgeS005G033082F02AtanH2 q11EdgeS005G033082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5f62f01ecdf4b10 : q11EdgeS005G033082F02AtanH1 = N3.frac (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanH1_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 1 5 = q11EdgeS005G033082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH1 = N3.frac (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5f62f01ecdf4b10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F02AtanH2 = N3.frac (135128252063343214808562605847903124820937893338924746412458131412205000877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0ca9d4f67712ac8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11517148139079439400625 : Int) * (135128252063343214808562605847903124820937893338924746412458131412205000877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-311258419357678144780425992344844165722019022130363501220496691289296012145865393596459295869625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH2) = N3.frac (-311258419357678144780425992344844165722019022130363501220496691289296012145865393596459295869625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-311258419357678144780425992344844165722019022130363501220496691289296012145865393596459295869625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH2)) = N3.frac (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH2)) = q11EdgeS005G033082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F02AtanDown ^ 2) 1 4 q11EdgeS005G033082F02AtanH2 q11EdgeS005G033082F02AtanH1 q11EdgeS005G033082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e99bd015afe9189f : q11EdgeS005G033082F02AtanH0 = N3.frac (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanH0_exact : hsum (-q11EdgeS005G033082F02AtanDown ^ 2) 0 6 = q11EdgeS005G033082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge8 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (-11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F02AtanH0 = N3.frac (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e99bd015afe9189f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F02AtanH1 = N3.frac (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5f62f01ecdf4b10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11517148139079439400625 : Int) * (163537226507837041910075393398020980327242191155071172782260713728443030848671726170978702806507477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-627827487981649385134515752966073204752984293867427084682110653908462669612457128359027276613669446746908087440820324375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH1) = N3.frac (-627827487981649385134515752966073204752984293867427084682110653908462669612457128359027276613669446746908087440820324375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-627827487981649385134515752966073204752984293867427084682110653908462669612457128359027276613669446746908087440820324375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH1)) = N3.frac (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F02AtanDown ^ 2)) * q11EdgeS005G033082F02AtanH1)) = q11EdgeS005G033082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F02AtanDown ^ 2) 0 5 q11EdgeS005G033082F02AtanH1 q11EdgeS005G033082F02AtanH0 q11EdgeS005G033082F02AtanH1_exact hBridge33
theorem q11EdgeS005G033082F02AtanP0_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8aa5fb693593298 : q11EdgeS005G033082F02AtanP1 = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanP1_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP1 = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8aa5fb693593298
  have hBridge2 : q11EdgeS005G033082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge10 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11517148139079439400625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F02AtanP0 * (q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11517148139079439400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11517148139079439400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F02AtanP0 * (q11EdgeS005G033082F02AtanDown ^ 2)) = q11EdgeS005G033082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02AtanDown ^ 2) 0 q11EdgeS005G033082F02AtanP0 q11EdgeS005G033082F02AtanP1 q11EdgeS005G033082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec4196255befebd8 : q11EdgeS005G033082F02AtanP2 = N3.frac (132644701257500994011149298992121659250390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanP2_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP2 = N3.frac (132644701257500994011149298992121659250390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec4196255befebd8
  have hBridge2 : q11EdgeS005G033082F02AtanP1 = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8aa5fb693593298
  have hBridge3 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge10 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11517148139079439400625 : Int) * (11517148139079439400625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (132644701257500994011149298992121659250390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F02AtanP1 * (q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (132644701257500994011149298992121659250390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132644701257500994011149298992121659250390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (132644701257500994011149298992121659250390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F02AtanP1 * (q11EdgeS005G033082F02AtanDown ^ 2)) = q11EdgeS005G033082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02AtanDown ^ 2) 1 q11EdgeS005G033082F02AtanP1 q11EdgeS005G033082F02AtanP2 q11EdgeS005G033082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_81499e41512791f4 : q11EdgeS005G033082F02AtanP3 = N3.frac (1527688674246575748530136356887855958376551582949728393047119140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanP3_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP3 = N3.frac (1527688674246575748530136356887855958376551582949728393047119140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81499e41512791f4
  have hBridge2 : q11EdgeS005G033082F02AtanP2 = N3.frac (132644701257500994011149298992121659250390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec4196255befebd8
  have hBridge3 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge10 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132644701257500994011149298992121659250390625 : Int) * (11517148139079439400625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1527688674246575748530136356887855958376551582949728393047119140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F02AtanP2 * (q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (1527688674246575748530136356887855958376551582949728393047119140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1527688674246575748530136356887855958376551582949728393047119140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1527688674246575748530136356887855958376551582949728393047119140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F02AtanP2 * (q11EdgeS005G033082F02AtanDown ^ 2)) = q11EdgeS005G033082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02AtanDown ^ 2) 2 q11EdgeS005G033082F02AtanP2 q11EdgeS005G033082F02AtanP3 q11EdgeS005G033082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6891d4202fbd7652 : q11EdgeS005G033082F02AtanP4 = N3.frac (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanP4_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP4 = N3.frac (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6891d4202fbd7652
  have hBridge2 : q11EdgeS005G033082F02AtanP3 = N3.frac (1527688674246575748530136356887855958376551582949728393047119140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81499e41512791f4
  have hBridge3 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge10 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1527688674246575748530136356887855958376551582949728393047119140625 : Int) * (11517148139079439400625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F02AtanP3 * (q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F02AtanP3 * (q11EdgeS005G033082F02AtanDown ^ 2)) = q11EdgeS005G033082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02AtanDown ^ 2) 3 q11EdgeS005G033082F02AtanP3 q11EdgeS005G033082F02AtanP4 q11EdgeS005G033082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_507efe842f6cb68d : q11EdgeS005G033082F02AtanP5 = N3.frac (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanP5_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP5 = N3.frac (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_507efe842f6cb68d
  have hBridge2 : q11EdgeS005G033082F02AtanP4 = N3.frac (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6891d4202fbd7652
  have hBridge3 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge10 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17594616771691685781930140779069104839657254892481736698342010142810705608789215087890625 : Int) * (11517148139079439400625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F02AtanP4 * (q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F02AtanP4 * (q11EdgeS005G033082F02AtanDown ^ 2)) = q11EdgeS005G033082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02AtanDown ^ 2) 4 q11EdgeS005G033082F02AtanP4 q11EdgeS005G033082F02AtanP5 q11EdgeS005G033082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9883a357e44044bc : q11EdgeS005G033082F02AtanP6 = N3.frac (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanP6_exact : (q11EdgeS005G033082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G033082F02AtanP6 = N3.frac (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9883a357e44044bc
  have hBridge2 : q11EdgeS005G033082F02AtanP5 = N3.frac (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_507efe842f6cb68d
  have hBridge3 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107317976775 : Int) * (-107317976775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11517148139079439400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F02AtanDown ^ 2) = (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanDown) := pow_two q11EdgeS005G033082F02AtanDown
  have hBridge10 : (q11EdgeS005G033082F02AtanDown ^ 2) = N3.frac (11517148139079439400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202639807809904792595699240687476115795565566816712337965889284483866798048546123699165774132843112945556640625 : Int) * (11517148139079439400625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F02AtanP5 * (q11EdgeS005G033082F02AtanDown ^ 2)) = N3.frac (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F02AtanP5 * (q11EdgeS005G033082F02AtanDown ^ 2)) = q11EdgeS005G033082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F02AtanDown ^ 2) 5 q11EdgeS005G033082F02AtanP5 q11EdgeS005G033082F02AtanP6 q11EdgeS005G033082F02AtanP5_exact hBridge19
def q11EdgeS005G033082F02AtanSeries : QI := ⟨((-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275 : Rat) / (1001 * 2 ^ 520)), ((-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G033082F02AtanShifted : QI := ⟨((241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961 : Rat) / (477313995361328125 * 2 ^ 520)), ((241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082F02AtanPositive : QI := ⟨((2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082F02AtanValue : QI := ⟨((48897845361 : Rat) / 34359738368), ((782365525777 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ad226beaec99e8df : q11EdgeS005G033082F02AtanSeries.lo = N3.frac (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43320155e02fccfc : q11EdgeS005G033082F02AtanSeries.hi = N3.frac (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanSeries_exact : atser q11EdgeS005G033082F02AtanRatio = q11EdgeS005G033082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082F02AtanRatio q11EdgeS005G033082F02AtanDown q11EdgeS005G033082F02AtanUp q11EdgeS005G033082F02AtanH0 q11EdgeS005G033082F02AtanP6 q11EdgeS005G033082F02AtanSeries
    q11EdgeS005G033082F02AtanDown_exact q11EdgeS005G033082F02AtanUp_exact q11EdgeS005G033082F02AtanH0_exact q11EdgeS005G033082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F02AtanDown = N3.frac (-107317976775) (1099511627776) := by simp only [q11EdgeS005G033082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F02AtanUp = N3.frac (-53658988387) (549755813888) := by simp only [q11EdgeS005G033082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F02AtanH0 = N3.frac (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e99bd015afe9189f
  have hBridge7 : q11EdgeS005G033082F02AtanP6 = N3.frac (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9883a357e44044bc
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-107317976775 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-107317976775 : Int) * (198205413124710312018371260491265841118634361753982783403278659799721404225684314858123664925956943573817636154460736665577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-21271003922396941443790570306729142627520442454430872613022914671239627810162376160425902892601729365104946574909817650125783427974175 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanH0) = N3.frac (-21271003922396941443790570306729142627520442454430872613022914671239627810162376160425902892601729365104946574909817650125783427974175) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G033082F02AtanDown) = N3.frac (107317976775) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-107317976775) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (107317976775 : Int) * (2333832685421260232685922519949595913274827187898381480962988835634460745123210311136825315125897233949511657912864744663238525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) = N3.frac (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) / (13 : Rat)) = N3.frac (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-21271003922396941443790570306729142627520442454430872613022914671239627810162376160425902892601729365104946574909817650125783427974175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanH0) - (((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) / (13 : Rat))) = N3.frac (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-21271003922396941443790570306729142627520442454430872613022914671239627810162376160425902892601729365104946574909817650125783427974175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (250462201930774686742618928865400208391462818343017064834076140497203350634781878684022343015913095554030433626484563641485737264156341552734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-334295856061807002442766221005273074159449302592477521540744077071290783096503497180240593517408695852559935371470505102440261366965903386987336812689472515525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanH0) + (((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) / (13 : Rat))) = N3.frac (-334295856061807002442766221005273074159449302592477521540744077071290783096503497180240593517408695852559935371470505102440261366965903386987336812689472515525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-53658988387 : Int) * 1099511627776 - (-107317976775 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G033082F02AtanUp - q11EdgeS005G033082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-334295856061807002442766221005273074159449302592477521540744077071290783096503497180240593517408695852559935371470505102440261366965903386987336812689472515525 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanH0) + (((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F02AtanUp - q11EdgeS005G033082F02AtanDown)) = N3.frac (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G033082F02AtanSeries.lo = N3.frac (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad226beaec99e8df
  have hBridge53 : q11EdgeS005G033082F02AtanSeries.hi = N3.frac (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43320155e02fccfc
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanH0) - (((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) / (13 : Rat))) = q11EdgeS005G033082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G033082F02AtanDown * q11EdgeS005G033082F02AtanH0) + (((-q11EdgeS005G033082F02AtanDown) * q11EdgeS005G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F02AtanUp - q11EdgeS005G033082F02AtanDown)) = q11EdgeS005G033082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_96fcf3e39045c809 : q11EdgeS005G033082F02AtanShifted.lo = N3.frac (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca2321364e326467 : q11EdgeS005G033082F02AtanShifted.hi = N3.frac (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanShifted_exact : atanS q11EdgeS005G033082F02AtanReduced = q11EdgeS005G033082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082F02AtanReduced q11EdgeS005G033082F02AtanRatio q11EdgeS005G033082F02AtanIndex q11EdgeS005G033082F02AtanSeries q11EdgeS005G033082F02AtanShifted
    q11EdgeS005G033082F02AtanIndex_exact q11EdgeS005G033082F02AtanRatio_exact q11EdgeS005G033082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F02AtanSeries.lo = N3.frac (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad226beaec99e8df
  have hBridge9 : q11EdgeS005G033082F02AtanSeries.hi = N3.frac (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43320155e02fccfc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-334295856061845573621863560307031437474494574224569806814768901699275230822140066496238349926726035293384385988185825789218739989766692190526016889288593609275 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082F02AtanSeries.lo) = N3.frac (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-334295856058682132143899912781660095332426343120423174799936440949280766979918500069682008131668269443393379908339518344387733337447559963332369239097876049349 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082F02AtanSeries.hi) = N3.frac (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082F02AtanShifted.lo = N3.frac (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96fcf3e39045c809
  have hBridge21 : q11EdgeS005G033082F02AtanShifted.hi = N3.frac (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2321364e326467
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082F02AtanSeries.lo) = q11EdgeS005G033082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082F02AtanSeries.hi) = q11EdgeS005G033082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0b03a809b5393085 : q11EdgeS005G033082F02AtanPositive.lo = N3.frac (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fed50b1e88bed03 : q11EdgeS005G033082F02AtanPositive.hi = N3.frac (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F02AtanPositive_exact : atanP q11EdgeS005G033082F02AtanMagnitude = q11EdgeS005G033082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082F02AtanMagnitude q11EdgeS005G033082F02AtanReduced q11EdgeS005G033082F02AtanShifted q11EdgeS005G033082F02AtanPositive
    q11EdgeS005G033082F02AtanReduced_exact q11EdgeS005G033082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F02AtanMagnitude = N3.frac (478349731602741014633309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (478349731602741014633309 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082F02AtanShifted.lo = N3.frac (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96fcf3e39045c809
  have hBridge24 : q11EdgeS005G033082F02AtanShifted.hi = N3.frac (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2321364e326467
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (241951696932619304588670879960816594570268612261041721200074696361074524198549826006376097001509982104755897226403508841946577941513305338122652236997189007436033236275924087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F02AtanShifted.hi) = N3.frac (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (241951696931110858140900136598789386973124907940121202980451528614798664100175733737813269642482682434457469511031221351882300168599370360548872768375728130788853345490989961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F02AtanShifted.lo) = N3.frac (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082F02AtanPositive.lo = N3.frac (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b03a809b5393085
  have hBridge46 : q11EdgeS005G033082F02AtanPositive.hi = N3.frac (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fed50b1e88bed03
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F02AtanShifted.hi) = q11EdgeS005G033082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F02AtanShifted.lo) = q11EdgeS005G033082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082F02AtanValue_exact : atanI q11EdgeS005G033082F02AtanArgument = q11EdgeS005G033082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082F02AtanArgument q11EdgeS005G033082F02AtanMagnitude q11EdgeS005G033082F02AtanPositive q11EdgeS005G033082F02AtanValue
    q11EdgeS005G033082F02AtanMagnitude_exact q11EdgeS005G033082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F02AtanArgument = N3.frac (478349731602741014633309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71161609977950000000000 ≤ (478349731602741014633309 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G033082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F02AtanPositive.lo = N3.frac (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b03a809b5393085
  have hBridge10 : q11EdgeS005G033082F02AtanPositive.hi = N3.frac (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fed50b1e88bed03
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1564731051552 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 899519593011952394417740804745193033945492426842149895208165474360433382252448010557720008490072343253508846181531076100375480989033254250727447061521796630328577462766665728 rfl
  have hInt13 : (2331534189562991465408325634246449900644112811509172340787456673269216270710861468727913452742921945838208194551135723870301112665123594151555544649515582564062291178406966153 : Int) * 1099511627776 < ((1564731051552 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 738812406240066611523860638517020341738936917202404031928221855371681582848091604161356672719042687400509939224312739439737755912182384972463480996960891369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G033082F02AtanPositive.lo) = N3.frac (1564731051552) 1099511627776 := root129_rdn_cert (1564731051552 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1564731051554 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 919742011968093805603700412205025736734162442630064232941487542793776754714738093991935472171249143201936192831044404614987806070048882351066870229874862979257458715938258943 rfl
  have hInt17 : (2331534189564499911864288037604737203270964523046403925885501987735714900444917497645136854927451943582102005672553586513635484365066748206829890302643121636825425709484313719 : Int) * 1099511627776 ≤ (1564731051554 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 718589987283925200337901031057187638950266901414489694194899786938338210385801520727141209037865887452082592574799410925125430831166756872124057828607825020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G033082F02AtanPositive.hi) = N3.frac (1564731051554) 1099511627776 := root129_rup_cert (1564731051554 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G033082F02AtanValue.lo = N3.frac (48897845361) (34359738368) := by simp only [q11EdgeS005G033082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G033082F02AtanValue.hi = N3.frac (782365525777) (549755813888) := by simp only [q11EdgeS005G033082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1564731051552 : Int) * 34359738368 = (48897845361 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G033082F02AtanPositive.lo) = q11EdgeS005G033082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1564731051554 : Int) * 549755813888 = (782365525777 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G033082F02AtanPositive.hi) = q11EdgeS005G033082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G033082F02 : EV := ⟨⟨((276264102797 : Rat) / 1099511627776), ((276264102877 : Rat) / 1099511627776)⟩, ⟨((981162082337 : Rat) / 1099511627776), ((1962324164739 : Rat) / 2199023255552)⟩, ⟨((48897845361 : Rat) / 34359738368), ((782365525777 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G033082F02AtU_exact : edge q11EdgeS005G033082F02U q11EdgeS005G033082Y = q11EdgeS005G033082F02 := by
  refine q11Edge082_exact q11EdgeS005G033082F02U q11EdgeS005G033082Y q11EdgeS005G033082F02LogArgument q11EdgeS005G033082F02AtanArgument q11EdgeS005G033082F02LogValue q11EdgeS005G033082F02AtanValue q11EdgeS005G033082F02
    q11EdgeS005G033082F02LogArgument_exact q11EdgeS005G033082F02AtanArgument_exact q11EdgeS005G033082F02LogValue_exact q11EdgeS005G033082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F02U = N3.frac (478349731602741014633309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 198130364968397742205000 ≤ (478349731602741014633309 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G033082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082F02LogValue.lo = N3.frac (981162082337) (549755813888) := by simp only [q11EdgeS005G033082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082F02LogValue.hi = N3.frac (1962324164739) (1099511627776) := by simp only [q11EdgeS005G033082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (981162082337 : Int) * (1099511627776 : Int) = (981162082337 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) = N3.frac (981162082337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1962324164739 : Int) * (2199023255552 : Int) = (1962324164739 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) = N3.frac (1962324164739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082F02AtanValue.lo = N3.frac (48897845361) (34359738368) := by simp only [q11EdgeS005G033082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082F02AtanValue.hi = N3.frac (782365525777) (549755813888) := by simp only [q11EdgeS005G033082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((981162082337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-118349545439 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) - (1 : Rat)) = N3.frac (-118349545439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (478349731602741014633309 : Int) * (-118349545439 : Int) * (217846640098255968330422765486080000 : Int) = (-56612473296052052008293767418427651 : Int) * 198130364968397742205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) - (1 : Rat))) = N3.frac (-56612473296052052008293767418427651) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (10637042973547654703633924096 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (48897845361 : Int) * (10637042973547654703633924096 : Int) = (5436952188033740187171796875 : Int) * 39626072993679548441 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.lo) = N3.frac (5436952188033740187171796875) (10637042973547654703633924096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (10637042973547654703633924096 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-56612473296052052008293767418427651 : Int) * 10637042973547654703633924096 + (5436952188033740187171796875 : Int) * 217846640098255968330422765486080000) * (217846640098255968330422765486080000 : Int) = (54736307514878947024984632581572349 : Int) * 217846640098255968330422765486080000 * 10637042973547654703633924096 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.lo)) = N3.frac (54736307514878947024984632581572349) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1962324164739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-236699090813 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) - (1 : Rat)) = N3.frac (-236699090813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (478349731602741014633309 : Int) * (-236699090813 : Int) * (435693280196511936660845530972160000 : Int) = (-113224946561011371462409368885690217 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) - (1 : Rat))) = N3.frac (-113224946561011371462409368885690217) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (782365525777 : Int) * (170192687576762475258142785536 : Int) = (86991235008651033010339296875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.hi) = N3.frac (86991235008651033010339296875) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-113224946561011371462409368885690217 : Int) * 170192687576762475258142785536 + (86991235008651033010339296875 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (109472615061135273044059231114309783 : Int) * 435693280196511936660845530972160000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.hi)) = N3.frac (109472615061135273044059231114309783) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (217846640098255968330422765486080000 : Nat) := by decide +kernel
  have hInt79 : (276264102797 : Int) * 217846640098255968330422765486080000 ≤ (54736307514878947024984632581572349 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (54736307514878947024984632581572349 : Int) * 1099511627776 < ((276264102797 : Int)+1) * 217846640098255968330422765486080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.lo))) = N3.frac (276264102797) 1099511627776 := root129_rdn_cert (276264102797 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt83 : ((276264102877 : Int)-1) * 435693280196511936660845530972160000 < (109472615061135273044059231114309783 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (109472615061135273044059231114309783 : Int) * 1099511627776 ≤ (276264102877 : Int) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.hi))) = N3.frac (276264102877) 1099511627776 := root129_rup_cert (276264102877 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082F02.g.lo = N3.frac (276264102797) (1099511627776) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (276264102797 : Int) * 1099511627776 = (276264102797 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.lo))) = q11EdgeS005G033082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082F02.g.hi = N3.frac (276264102877) (1099511627776) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (276264102877 : Int) * 1099511627776 = (276264102877 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F02AtanValue.hi))) = q11EdgeS005G033082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082F02.l.lo = N3.frac (981162082337) (1099511627776) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (981162082337 : Int) * 1099511627776 = (981162082337 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.lo) = q11EdgeS005G033082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082F02.l.hi = N3.frac (1962324164739) (2199023255552) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1962324164739 : Int) * 2199023255552 = (1962324164739 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F02LogValue.hi) = q11EdgeS005G033082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082F02.a.lo = N3.frac (48897845361) (34359738368) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (48897845361 : Int) * 34359738368 = (48897845361 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082F02AtanValue.lo = q11EdgeS005G033082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082F02.a.hi = N3.frac (782365525777) (549755813888) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (782365525777 : Int) * 549755813888 = (782365525777 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082F02AtanValue.hi = q11EdgeS005G033082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082F02_exact : edge (q11EdgeS005G033082X + frequencyEdge 2) q11EdgeS005G033082Y = q11EdgeS005G033082F02 := by
  rw [q11EdgeS005G033082F02U_exact]
  exact q11EdgeS005G033082F02AtU_exact

end Li2Lean.P0.Q11Data
end
