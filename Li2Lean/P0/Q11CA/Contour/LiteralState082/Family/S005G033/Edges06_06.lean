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

def q11EdgeS005G033082P06U : Rat := ((-215106545786651083084191 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082P06LogArgument : Rat := ((51334800774918491823802669277720771664794124481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082P06AtanArgument : Rat := ((-215106545786651083084191 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082P06U_exact : q11EdgeS005G033082X - pinnedEdge 6 = q11EdgeS005G033082P06U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (32 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (-215106545786651083084191 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 6) = N3.frac (-215106545786651083084191) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P06U = N3.frac (-215106545786651083084191) (198130364968397742205000) := by simp only [q11EdgeS005G033082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-215106545786651083084191 : Int) * 198130364968397742205000 = (-215106545786651083084191 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 6) = q11EdgeS005G033082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P06LogArgument_exact : q11EdgeS005G033082P06U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P06LogArgument := by
  have hBridge1 : q11EdgeS005G033082P06U = N3.frac (-215106545786651083084191) (198130364968397742205000) := by simp only [q11EdgeS005G033082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-215106545786651083084191 : Int) * (-215106545786651083084191 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (46270826040264618824316466777720771664794124481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06U * q11EdgeS005G033082P06U) = N3.frac (46270826040264618824316466777720771664794124481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06U ^ 2) = (q11EdgeS005G033082P06U * q11EdgeS005G033082P06U) := pow_two q11EdgeS005G033082P06U
  have hBridge8 : (q11EdgeS005G033082P06U ^ 2) = N3.frac (46270826040264618824316466777720771664794124481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((46270826040264618824316466777720771664794124481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (51334800774918491823802669277720771664794124481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P06U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P06LogArgument = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51334800774918491823802669277720771664794124481 : Int) * 39255641522510491257503812347741638262025000000 = (51334800774918491823802669277720771664794124481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P06U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P06AtanArgument_exact : q11EdgeS005G033082P06U / q11EdgeS005G033082Y = q11EdgeS005G033082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P06U = N3.frac (-215106545786651083084191) (198130364968397742205000) := by simp only [q11EdgeS005G033082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-215106545786651083084191 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-215106545786651083084191 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06U / q11EdgeS005G033082Y) = N3.frac (-215106545786651083084191) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P06AtanArgument = N3.frac (-215106545786651083084191) (71161609977950000000000) := by simp only [q11EdgeS005G033082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-215106545786651083084191 : Int) * 71161609977950000000000 = (-215106545786651083084191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P06U / q11EdgeS005G033082Y) = q11EdgeS005G033082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P06LogK : Int := 0
def q11EdgeS005G033082P06LogDown : Rat := ((1437836911395 : Rat) / 1099511627776)
def q11EdgeS005G033082P06LogUp : Rat := ((359459227849 : Rat) / 274877906944)
def q11EdgeS005G033082P06LogY : Rat := ((338325283619 : Rat) / 2537348539171)
theorem q11EdgeS005G033082P06LogK_exact : logRed q11EdgeS005G033082P06LogArgument = q11EdgeS005G033082P06LogK := by
  have hBridge1 : q11EdgeS005G033082P06LogArgument = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3278362392026154773903049338494251552579886079 : Int) * 51334800774918491823802669277720771664794124481 + (4287131065381837262832385094999924586437937501 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P06LogArgument.num = (51334800774918491823802669277720771664794124481 : Int) ∧ q11EdgeS005G033082P06LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-3278362392026154773903049338494251552579886079) (4287131065381837262832385094999924586437937501) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 51334800774918491823802669277720771664794124481 := by decide +kernel
  have hInt6 : (51334800774918491823802669277720771664794124481 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 51334800774918491823802669277720771664794124481 = 155 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (78511283045020982515007624695483276524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51334800774918491823802669277720771664794124481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (51334800774918491823802669277720771664794124481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P06LogArgument / pow2z (1 : Int)) = N3.frac (51334800774918491823802669277720771664794124481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (78511283045020982515007624695483276524050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (51334800774918491823802669277720771664794124481 : Int) * 3 ≤ (4 : Int) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (78511283045020982515007624695483276524050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (51334800774918491823802669277720771664794124481 : Int) * 3 < (2 : Int) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G033082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (155 : Int) - 154 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51334800774918491823802669277720771664794124481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G033082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G033082P06LogDown_exact : rdn (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK) = q11EdgeS005G033082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogArgument = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51334800774918491823802669277720771664794124481 : Int) * 1 * (39255641522510491257503812347741638262025000000 : Int) = (51334800774918491823802669277720771664794124481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK) = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39255641522510491257503812347741638262025000000 : Nat) := by decide +kernel
  have hInt17 : (1437836911395 : Int) * 39255641522510491257503812347741638262025000000 ≤ (51334800774918491823802669277720771664794124481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (51334800774918491823802669277720771664794124481 : Int) * 1099511627776 < ((1437836911395 : Int)+1) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK)) = N3.frac (1437836911395) 1099511627776 := root129_rdn_cert (1437836911395 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P06LogDown = N3.frac (1437836911395) (1099511627776) := by simp only [q11EdgeS005G033082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1437836911395 : Int) * 1099511627776 = (1437836911395 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK)) = q11EdgeS005G033082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P06LogUp_exact : rup (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK) = q11EdgeS005G033082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogArgument = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51334800774918491823802669277720771664794124481 : Int) * 1 * (39255641522510491257503812347741638262025000000 : Int) = (51334800774918491823802669277720771664794124481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK) = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39255641522510491257503812347741638262025000000 : Nat) := by decide +kernel
  have hInt17 : ((1437836911396 : Int)-1) * 39255641522510491257503812347741638262025000000 < (51334800774918491823802669277720771664794124481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (51334800774918491823802669277720771664794124481 : Int) * 1099511627776 ≤ (1437836911396 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK)) = N3.frac (1437836911396) 1099511627776 := root129_rup_cert (1437836911396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P06LogUp = N3.frac (359459227849) (274877906944) := by simp only [q11EdgeS005G033082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1437836911396 : Int) * 274877906944 = (359459227849 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082P06LogArgument / pow2z q11EdgeS005G033082P06LogK)) = q11EdgeS005G033082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P06LogY_exact : logCoordinate q11EdgeS005G033082P06LogDown = q11EdgeS005G033082P06LogY := by
  have hBridge1 : q11EdgeS005G033082P06LogDown = N3.frac (1437836911395) (1099511627776) := by simp only [q11EdgeS005G033082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1437836911395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (338325283619 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P06LogDown - (1 : Rat)) = N3.frac (338325283619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1437836911395 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2537348539171 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P06LogDown + (1 : Rat)) = N3.frac (2537348539171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (338325283619 : Int) * 1099511627776 * (2537348539171 : Int) = (338325283619 : Int) * 1099511627776 * (2537348539171 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P06LogDown - (1 : Rat)) / (q11EdgeS005G033082P06LogDown + (1 : Rat))) = N3.frac (338325283619) (2537348539171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P06LogDown = ((q11EdgeS005G033082P06LogDown - (1 : Rat)) / (q11EdgeS005G033082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P06LogDown = N3.frac (338325283619) (2537348539171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (338325283619 : Int) * 2537348539171 = (338325283619 : Int) * 2537348539171 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P06LogDown = q11EdgeS005G033082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P06LogH0 : Rat := ((38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228 : Rat) / 38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465)
def q11EdgeS005G033082P06LogH1 : Rat := ((2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483 : Rat) / 5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865)
def q11EdgeS005G033082P06LogH2 : Rat := ((187314293333282839421956271248169239529308499005393594713357447645271668938848 : Rat) / 924664116415455053685324702323624481459270814616734267676098087314013233575265)
def q11EdgeS005G033082P06LogH3 : Rat := ((4161081390583790286103523571330325669181378482866719 : Rat) / 28724583801668196993248756663200715229127978850792133)
def q11EdgeS005G033082P06LogH4 : Rat := ((71849689679388176042674100 : Rat) / 637375623314087564415356859)
def q11EdgeS005G033082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P06LogP1 : Rat := ((114463997535876789737161 : Rat) / 6438137609233207721367241)
def q11EdgeS005G033082P06LogP2 : Rat := ((13102006731893207792851988764039460855464339921 : Rat) / 41449615875423083684341640206638838714470387952081)
def q11EdgeS005G033082P06LogP3 : Rat := ((1499708066274465247722991130763476396165597480129840821544941949504281 : Rat) / 266858330855831184324769033859631884981030538128927638578960486959311178521)
def q11EdgeS005G033082P06LogP4 : Rat := ((171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241 : Rat) / 1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561)
def q11EdgeS005G033082P06LogP5 : Rat := ((19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801 : Rat) / 11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201)
def q11EdgeS005G033082P06LogP6 : Rat := ((2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961 : Rat) / 71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441)
theorem q11EdgeS005G033082P06LogH6_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 6 0 = q11EdgeS005G033082P06LogH6 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P06LogH5_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 5 1 = q11EdgeS005G033082P06LogH5 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114463997535876789737161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6438137609233207721367241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH6)) = q11EdgeS005G033082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 5 0 q11EdgeS005G033082P06LogH6 q11EdgeS005G033082P06LogH5 q11EdgeS005G033082P06LogH6_exact hBridge32
theorem q11EdgeS005G033082P06LogH4_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 4 2 = q11EdgeS005G033082P06LogH4 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH4 = N3.frac (71849689679388176042674100) (637375623314087564415356859) := by simp only [q11EdgeS005G033082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70819513701565284935039651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114463997535876789737161 : Int) * (1 : Int) * (70819513701565284935039651 : Int) = (114463997535876789737161 : Int) * 6438137609233207721367241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH5) = N3.frac (114463997535876789737161) (70819513701565284935039651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70819513701565284935039651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (637375623314087564415356859 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70819513701565284935039651 + (114463997535876789737161 : Int) * 9) * (637375623314087564415356859 : Int) = (71849689679388176042674100 : Int) * 9 * 70819513701565284935039651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH5)) = N3.frac (71849689679388176042674100) (637375623314087564415356859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (637375623314087564415356859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (637375623314087564415356859 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71849689679388176042674100 : Int) * 637375623314087564415356859 = (71849689679388176042674100 : Int) * 637375623314087564415356859 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH5)) = q11EdgeS005G033082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 4 1 q11EdgeS005G033082P06LogH5 q11EdgeS005G033082P06LogH4 q11EdgeS005G033082P06LogH5_exact hBridge32
theorem q11EdgeS005G033082P06LogH3_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 3 3 = q11EdgeS005G033082P06LogH3 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH3 = N3.frac (4161081390583790286103523571330325669181378482866719) (28724583801668196993248756663200715229127978850792133) := by simp only [q11EdgeS005G033082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P06LogH4 = N3.frac (71849689679388176042674100) (637375623314087564415356859) := by simp only [q11EdgeS005G033082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (637375623314087564415356859 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4103511971666885284749822380457245032732568407256019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114463997535876789737161 : Int) * (71849689679388176042674100 : Int) * (4103511971666885284749822380457245032732568407256019 : Int) = (8224202702415000193385884410440090921258582230100 : Int) * 6438137609233207721367241 * 637375623314087564415356859 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH4) = N3.frac (8224202702415000193385884410440090921258582230100) (4103511971666885284749822380457245032732568407256019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4103511971666885284749822380457245032732568407256019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28724583801668196993248756663200715229127978850792133 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4103511971666885284749822380457245032732568407256019 + (8224202702415000193385884410440090921258582230100 : Int) * 7) * (28724583801668196993248756663200715229127978850792133 : Int) = (4161081390583790286103523571330325669181378482866719 : Int) * 7 * 4103511971666885284749822380457245032732568407256019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH4)) = N3.frac (4161081390583790286103523571330325669181378482866719) (28724583801668196993248756663200715229127978850792133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28724583801668196993248756663200715229127978850792133 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28724583801668196993248756663200715229127978850792133 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4161081390583790286103523571330325669181378482866719 : Int) * 28724583801668196993248756663200715229127978850792133 = (4161081390583790286103523571330325669181378482866719 : Int) * 28724583801668196993248756663200715229127978850792133 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH4)) = q11EdgeS005G033082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 3 2 q11EdgeS005G033082P06LogH4 q11EdgeS005G033082P06LogH3 q11EdgeS005G033082P06LogH4_exact hBridge32
theorem q11EdgeS005G033082P06LogH2_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 2 4 = q11EdgeS005G033082P06LogH2 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH2 = N3.frac (187314293333282839421956271248169239529308499005393594713357447645271668938848) (924664116415455053685324702323624481459270814616734267676098087314013233575265) := by simp only [q11EdgeS005G033082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P06LogH3 = N3.frac (4161081390583790286103523571330325669181378482866719) (28724583801668196993248756663200715229127978850792133) := by simp only [q11EdgeS005G033082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28724583801668196993248756663200715229127978850792133 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (184932823283091010737064940464724896291854162923346853535219617462802646715053 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114463997535876789737161 : Int) * (4161081390583790286103523571330325669181378482866719 : Int) * (184932823283091010737064940464724896291854162923346853535219617462802646715053 : Int) = (476294010038365736978266156688868647490867216409348235627566036493804444759 : Int) * 6438137609233207721367241 * 28724583801668196993248756663200715229127978850792133 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH3) = N3.frac (476294010038365736978266156688868647490867216409348235627566036493804444759) (184932823283091010737064940464724896291854162923346853535219617462802646715053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (184932823283091010737064940464724896291854162923346853535219617462802646715053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (924664116415455053685324702323624481459270814616734267676098087314013233575265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 184932823283091010737064940464724896291854162923346853535219617462802646715053 + (476294010038365736978266156688868647490867216409348235627566036493804444759 : Int) * 5) * (924664116415455053685324702323624481459270814616734267676098087314013233575265 : Int) = (187314293333282839421956271248169239529308499005393594713357447645271668938848 : Int) * 5 * 184932823283091010737064940464724896291854162923346853535219617462802646715053 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH3)) = N3.frac (187314293333282839421956271248169239529308499005393594713357447645271668938848) (924664116415455053685324702323624481459270814616734267676098087314013233575265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (924664116415455053685324702323624481459270814616734267676098087314013233575265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (924664116415455053685324702323624481459270814616734267676098087314013233575265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (187314293333282839421956271248169239529308499005393594713357447645271668938848 : Int) * 924664116415455053685324702323624481459270814616734267676098087314013233575265 = (187314293333282839421956271248169239529308499005393594713357447645271668938848 : Int) * 924664116415455053685324702323624481459270814616734267676098087314013233575265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH3)) = q11EdgeS005G033082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 2 3 q11EdgeS005G033082P06LogH3 q11EdgeS005G033082P06LogH2 q11EdgeS005G033082P06LogH3_exact hBridge32
theorem q11EdgeS005G033082P06LogH1_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 1 5 = q11EdgeS005G033082P06LogH1 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH1 = N3.frac (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483) (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865) := by simp only [q11EdgeS005G033082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P06LogH2 = N3.frac (187314293333282839421956271248169239529308499005393594713357447645271668938848) (924664116415455053685324702323624481459270814616734267676098087314013233575265) := by simp only [q11EdgeS005G033082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (924664116415455053685324702323624481459270814616734267676098087314013233575265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114463997535876789737161 : Int) * (187314293333282839421956271248169239529308499005393594713357447645271668938848 : Int) * (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) = (21440742810535389115070790972378284014985710519337270027173558398672345503478373102713012345702130528 : Int) * 6438137609233207721367241 * 924664116415455053685324702323624481459270814616734267676098087314013233575265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH2) = N3.frac (21440742810535389115070790972378284014985710519337270027173558398672345503478373102713012345702130528) (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 + (21440742810535389115070790972378284014985710519337270027173558398672345503478373102713012345702130528 : Int) * 3) * (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) = (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483 : Int) * 3 * 5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH2)) = N3.frac (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483) (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483 : Int) * 5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 = (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483 : Int) * 5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH2)) = q11EdgeS005G033082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 1 4 q11EdgeS005G033082P06LogH2 q11EdgeS005G033082P06LogH1 q11EdgeS005G033082P06LogH2_exact hBridge32
theorem q11EdgeS005G033082P06LogH0_exact : hsum (q11EdgeS005G033082P06LogY ^ 2) 0 6 = q11EdgeS005G033082P06LogH0 := by
  have hBridge1 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge8 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P06LogH0 = N3.frac (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228) (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465) := by simp only [q11EdgeS005G033082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P06LogH1 = N3.frac (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483) (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865) := by simp only [q11EdgeS005G033082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (114463997535876789737161 : Int) * (2005812350744780142981705642449335556555119987881676366253415653921114112875216074399579267856528428483 : Int) * (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) = (229593299973081745384178705531573998196987730951408488763282319122092216782122421084721966308830664098688446166072533955956763 : Int) * 6438137609233207721367241 * 5953114823802734261599904554430871817620402832087017288678726286567325302115213103890598766532478893865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH1) = N3.frac (229593299973081745384178705531573998196987730951408488763282319122092216782122421084721966308830664098688446166072533955956763) (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 + (229593299973081745384178705531573998196987730951408488763282319122092216782122421084721966308830664098688446166072533955956763 : Int) * 1) * (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) = (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228 : Int) * 1 * 38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH1)) = N3.frac (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228) (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228 : Int) * 38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 = (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228 : Int) * 38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P06LogY ^ 2) * q11EdgeS005G033082P06LogH1)) = q11EdgeS005G033082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 0 5 q11EdgeS005G033082P06LogH1 q11EdgeS005G033082P06LogH0 q11EdgeS005G033082P06LogH1_exact hBridge32
theorem q11EdgeS005G033082P06LogP0_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P06LogP0 := by
  have hBridge1 : q11EdgeS005G033082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P06LogP1_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P06LogP1 := by
  have hBridge1 : q11EdgeS005G033082P06LogP1 = N3.frac (114463997535876789737161) (6438137609233207721367241) := by simp only [q11EdgeS005G033082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge10 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (114463997535876789737161 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 1 * 6438137609233207721367241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogP0 * (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (114463997535876789737161 : Int) * 6438137609233207721367241 = (114463997535876789737161 : Int) * 6438137609233207721367241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P06LogP0 * (q11EdgeS005G033082P06LogY ^ 2)) = q11EdgeS005G033082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 0 q11EdgeS005G033082P06LogP0 q11EdgeS005G033082P06LogP1 q11EdgeS005G033082P06LogP0_exact hBridge19
theorem q11EdgeS005G033082P06LogP2_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P06LogP2 := by
  have hBridge1 : q11EdgeS005G033082P06LogP2 = N3.frac (13102006731893207792851988764039460855464339921) (41449615875423083684341640206638838714470387952081) := by simp only [q11EdgeS005G033082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P06LogP1 = N3.frac (114463997535876789737161) (6438137609233207721367241) := by simp only [q11EdgeS005G033082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge10 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge9.trans hBridge8
  have hInt11 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41449615875423083684341640206638838714470387952081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (114463997535876789737161 : Int) * (114463997535876789737161 : Int) * (41449615875423083684341640206638838714470387952081 : Int) = (13102006731893207792851988764039460855464339921 : Int) * 6438137609233207721367241 * 6438137609233207721367241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogP1 * (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (13102006731893207792851988764039460855464339921) (41449615875423083684341640206638838714470387952081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41449615875423083684341640206638838714470387952081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41449615875423083684341640206638838714470387952081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13102006731893207792851988764039460855464339921 : Int) * 41449615875423083684341640206638838714470387952081 = (13102006731893207792851988764039460855464339921 : Int) * 41449615875423083684341640206638838714470387952081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P06LogP1 * (q11EdgeS005G033082P06LogY ^ 2)) = q11EdgeS005G033082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 1 q11EdgeS005G033082P06LogP1 q11EdgeS005G033082P06LogP2 q11EdgeS005G033082P06LogP1_exact hBridge19
theorem q11EdgeS005G033082P06LogP3_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P06LogP3 := by
  have hBridge1 : q11EdgeS005G033082P06LogP3 = N3.frac (1499708066274465247722991130763476396165597480129840821544941949504281) (266858330855831184324769033859631884981030538128927638578960486959311178521) := by simp only [q11EdgeS005G033082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P06LogP2 = N3.frac (13102006731893207792851988764039460855464339921) (41449615875423083684341640206638838714470387952081) := by simp only [q11EdgeS005G033082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge10 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge9.trans hBridge8
  have hInt11 : (41449615875423083684341640206638838714470387952081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (266858330855831184324769033859631884981030538128927638578960486959311178521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13102006731893207792851988764039460855464339921 : Int) * (114463997535876789737161 : Int) * (266858330855831184324769033859631884981030538128927638578960486959311178521 : Int) = (1499708066274465247722991130763476396165597480129840821544941949504281 : Int) * 41449615875423083684341640206638838714470387952081 * 6438137609233207721367241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogP2 * (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (1499708066274465247722991130763476396165597480129840821544941949504281) (266858330855831184324769033859631884981030538128927638578960486959311178521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (266858330855831184324769033859631884981030538128927638578960486959311178521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (266858330855831184324769033859631884981030538128927638578960486959311178521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1499708066274465247722991130763476396165597480129840821544941949504281 : Int) * 266858330855831184324769033859631884981030538128927638578960486959311178521 = (1499708066274465247722991130763476396165597480129840821544941949504281 : Int) * 266858330855831184324769033859631884981030538128927638578960486959311178521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P06LogP2 * (q11EdgeS005G033082P06LogY ^ 2)) = q11EdgeS005G033082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 2 q11EdgeS005G033082P06LogP2 q11EdgeS005G033082P06LogP3 q11EdgeS005G033082P06LogP2_exact hBridge19
theorem q11EdgeS005G033082P06LogP4_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P06LogP4 := by
  have hBridge1 : q11EdgeS005G033082P06LogP4 = N3.frac (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241) (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561) := by simp only [q11EdgeS005G033082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P06LogP3 = N3.frac (1499708066274465247722991130763476396165597480129840821544941949504281) (266858330855831184324769033859631884981030538128927638578960486959311178521) := by simp only [q11EdgeS005G033082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge10 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge9.trans hBridge8
  have hInt11 : (266858330855831184324769033859631884981030538128927638578960486959311178521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1499708066274465247722991130763476396165597480129840821544941949504281 : Int) * (114463997535876789737161 : Int) * (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 : Int) = (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241 : Int) * 266858330855831184324769033859631884981030538128927638578960486959311178521 * 6438137609233207721367241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogP3 * (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241) (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241 : Int) * 1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 = (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241 : Int) * 1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P06LogP3 * (q11EdgeS005G033082P06LogY ^ 2)) = q11EdgeS005G033082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 3 q11EdgeS005G033082P06LogP3 q11EdgeS005G033082P06LogP4 q11EdgeS005G033082P06LogP3_exact hBridge19
theorem q11EdgeS005G033082P06LogP5_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P06LogP5 := by
  have hBridge1 : q11EdgeS005G033082P06LogP5 = N3.frac (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801) (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201) := by simp only [q11EdgeS005G033082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P06LogP4 = N3.frac (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241) (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561) := by simp only [q11EdgeS005G033082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge10 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge9.trans hBridge8
  have hInt11 : (1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (171662580402574935390054641107574295026008476068036973000096177253851272813802196472234286241 : Int) * (114463997535876789737161 : Int) * (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 : Int) = (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801 : Int) * 1718070656220125328023060477469227075792324049664362853875534281837611919802370304153130957152230561 * 6438137609233207721367241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogP4 * (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801) (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801 : Int) * 11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 = (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801 : Int) * 11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P06LogP4 * (q11EdgeS005G033082P06LogY ^ 2)) = q11EdgeS005G033082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 4 q11EdgeS005G033082P06LogP4 q11EdgeS005G033082P06LogP5 q11EdgeS005G033082P06LogP4_exact hBridge19
theorem q11EdgeS005G033082P06LogP6_exact : (q11EdgeS005G033082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P06LogP6 := by
  have hBridge1 : q11EdgeS005G033082P06LogP6 = N3.frac (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961) (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441) := by simp only [q11EdgeS005G033082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P06LogP5 = N3.frac (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801) (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201) := by simp only [q11EdgeS005G033082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge10 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge9.trans hBridge8
  have hInt11 : (11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19649185180202588700891551410420946341476535217603024411162522684257739541497792255240809968970243197202658828701801 : Int) * (114463997535876789737161 : Int) * (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 : Int) = (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961 : Int) * 11061175307130765999923743167219698391803941984442616898015414417259694577971158355608913298413713891412788954032903784452201 * 6438137609233207721367241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P06LogP5 * (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961) (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961 : Int) * 71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 = (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961 : Int) * 71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P06LogP5 * (q11EdgeS005G033082P06LogY ^ 2)) = q11EdgeS005G033082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06LogY ^ 2) 5 q11EdgeS005G033082P06LogP5 q11EdgeS005G033082P06LogP6 q11EdgeS005G033082P06LogP5_exact hBridge19
def q11EdgeS005G033082P06LogPositive : QI := ⟨((294970088743 : Rat) / 1099511627776), ((73742522191 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082P06LogPositive_exact : logPos q11EdgeS005G033082P06LogArgument q11EdgeS005G033082P06LogK = q11EdgeS005G033082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P06LogArgument q11EdgeS005G033082P06LogK q11EdgeS005G033082P06LogDown q11EdgeS005G033082P06LogUp q11EdgeS005G033082P06LogY q11EdgeS005G033082P06LogH0 q11EdgeS005G033082P06LogP6 q11EdgeS005G033082P06LogPositive
    q11EdgeS005G033082P06LogDown_exact q11EdgeS005G033082P06LogUp_exact q11EdgeS005G033082P06LogY_exact q11EdgeS005G033082P06LogH0_exact q11EdgeS005G033082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P06LogDown = N3.frac (1437836911395) (1099511627776) := by simp only [q11EdgeS005G033082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P06LogUp = N3.frac (359459227849) (274877906944) := by simp only [q11EdgeS005G033082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P06LogY = N3.frac (338325283619) (2537348539171) := by simp only [q11EdgeS005G033082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P06LogH0 = N3.frac (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228) (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465) := by simp only [q11EdgeS005G033082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P06LogP6 = N3.frac (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961) (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441) := by simp only [q11EdgeS005G033082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1437836911395 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2537348539171 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2537348539171 ≤ (338325283619 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (338325283619 : Int) * (38556565739181185935119948779947828925797646707045076040386693274926933929452186123269606545312349297844002171890084147082833228 : Int) * (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) = (13044661039083093112328230403760602241343780927963786756781249500673214863183985007454765730045339351136267540022764708355575263349177292132 : Int) * 2537348539171 * 38326972439208104189735770074416254927600658976093667551623410955804841712670063702184884579003518633745313725724011613126876465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0) = N3.frac (13044661039083093112328230403760602241343780927963786756781249500673214863183985007454765730045339351136267540022764708355575263349177292132) (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13044661039083093112328230403760602241343780927963786756781249500673214863183985007454765730045339351136267540022764708355575263349177292132 : Int) * (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) = (26089322078166186224656460807521204482687561855927573513562499001346429726367970014909531460090678702272535080045529416711150526698354584264 : Int) * 1 * 97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) = N3.frac (26089322078166186224656460807521204482687561855927573513562499001346429726367970014909531460090678702272535080045529416711150526698354584264) (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (180693137160052837123875340246197041299999679830387481479400576513799958934265295447345443140676199340024301734068069785031731008567266185907626860815976667511411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (338325283619 : Int) * (2249124284048695847769047037112535467150645895787165370673942938729161337241459366556796009043347715010409827162674504438928343221637326961 : Int) * (180693137160052837123875340246197041299999679830387481479400576513799958934265295447345443140676199340024301734068069785031731008567266185907626860815976667511411 : Int) = (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * 2537348539171 * 71213368747160261954107100085726428136304399377226996399604508621851413673653252770233918942487939848952246768924178763580455999779779647349931747441 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) = N3.frac (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859) (180693137160052837123875340246197041299999679830387481479400576513799958934265295447345443140676199340024301734068069785031731008567266185907626860815976667511411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2537348539171 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (338325283619 : Int) * (338325283619 : Int) * (6438137609233207721367241 : Int) = (114463997535876789737161 : Int) * 2537348539171 * 2537348539171 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) = N3.frac (114463997535876789737161) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082P06LogY ^ 2) = (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogY) := pow_two q11EdgeS005G033082P06LogY
  have hBridge38 : (q11EdgeS005G033082P06LogY ^ 2) = N3.frac (114463997535876789737161) (6438137609233207721367241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6438137609233207721367241 - (114463997535876789737161 : Int) * 1) * (6438137609233207721367241 : Int) = (6323673611697330931630080 : Int) * 1 * 6438137609233207721367241 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2)) = N3.frac (6323673611697330931630080) (6438137609233207721367241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (180693137160052837123875340246197041299999679830387481479400576513799958934265295447345443140676199340024301734068069785031731008567266185907626860815976667511411 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6438137609233207721367241 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (177480584079954647729353907879896769023227709383133943484496331242906135052313628343301929290038451153986579666696239297394669692668997840419665773017645637959680 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6323673611697330931630080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * 6438137609233207721367241 * (177480584079954647729353907879896769023227709383133943484496331242906135052313628343301929290038451153986579666696239297394669692668997840419665773017645637959680 : Int) = (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * 180693137160052837123875340246197041299999679830387481479400576513799958934265295447345443140676199340024301734068069785031731008567266185907626860815976667511411 * (6323673611697330931630080 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))) = N3.frac (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859) (177480584079954647729353907879896769023227709383133943484496331242906135052313628343301929290038451153986579666696239297394669692668997840419665773017645637959680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (177480584079954647729353907879896769023227709383133943484496331242906135052313628343301929290038451153986579666696239297394669692668997840419665773017645637959680 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * (88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 : Int) = (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * 1 * 177480584079954647729353907879896769023227709383133943484496331242906135052313628343301929290038451153986579666696239297394669692668997840419665773017645637959680 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2)))) = N3.frac (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859) (88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G033082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G033082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G033082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G033082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((359459227849 : Int) * 1099511627776 - (1437836911395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082P06LogUp - q11EdgeS005G033082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1437836911395 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1437836911395 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1437836911395 : Int) = (1 : Int) * 1099511627776 * (1437836911395 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082P06LogUp - q11EdgeS005G033082P06LogDown) / q11EdgeS005G033082P06LogDown) = N3.frac (1) (1437836911395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((26089322078166186224656460807521204482687561855927573513562499001346429726367970014909531460090678702272535080045529416711150526698354584264 : Int) * 88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 - (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * 97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515) * (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) = (1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855 : Int) * 97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 * 88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) = N3.frac (1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855) (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855 : Int) * 1 + (0 : Int) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608) * (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) = (1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855 : Int) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogK : Rat) * L2.lo)) = N3.frac (1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855) (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20499007461234761812740376360128076822182800433751970472459326258555658598542224073651372832999441108285449951503415638849084349503269250568471396783538071184343040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((26089322078166186224656460807521204482687561855927573513562499001346429726367970014909531460090678702272535080045529416711150526698354584264 : Int) * 88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 + (760935611295155340303530487240450180743938930491231041293317009918565848848226047275792093231517904546132488312236621764880706184878224821637360351859 : Int) * 97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515) * (20499007461234761812740376360128076822182800433751970472459326258555658598542224073651372832999441108285449951503415638849084349503269250568471396783538071184343040 : Int) = (5499345252601512205267068224175035765772929238952390958494926611038576069438522655227449912507928059452266493350396624493683741257997328841246814586432641115848133 : Int) * 97248887529471861769890420810804822401124262421048215974175386018235611962212271856642328887491823344202549566432916230885319205945930510515 * 88740292039977323864676953939948384511613854691566971742248165621453067526156814171650964645019225576993289833348119648697334846334498920209832886508822818979840 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) = N3.frac (5499345252601512205267068224175035765772929238952390958494926611038576069438522655227449912507928059452266493350396624493683741257997328841246814586432641115848133) (20499007461234761812740376360128076822182800433751970472459326258555658598542224073651372832999441108285449951503415638849084349503269250568471396783538071184343040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (20499007461234761812740376360128076822182800433751970472459326258555658598542224073651372832999441108285449951503415638849084349503269250568471396783538071184343040 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1437836911395 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5499345252601512205267068224175035765772929238952390958494926611038576069438522655227449912507928059452266493350396624493683741257997328841246814586432641115848133 : Int) * 1437836911395 + (1 : Int) * 20499007461234761812740376360128076822182800433751970472459326258555658598542224073651372832999441108285449951503415638849084349503269250568471396783538071184343040) * (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) = (1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017 : Int) * 20499007461234761812740376360128076822182800433751970472459326258555658598542224073651372832999441108285449951503415638849084349503269250568471396783538071184343040 * 1437836911395 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogUp - q11EdgeS005G033082P06LogDown) / q11EdgeS005G033082P06LogDown)) = N3.frac (1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017) (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017 : Int) * 1 + (0 : Int) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608) * (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Int) = (1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017 : Int) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogUp - q11EdgeS005G033082P06LogDown) / q11EdgeS005G033082P06LogDown)) + ((q11EdgeS005G033082P06LogK : Rat) * L2.hi)) = N3.frac (1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017) (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Nat) := by decide +kernel
  have hInt113 : (294970088743 : Int) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 ≤ (1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1099869050449991990569741291390960936133568251089738234521595573992212722171229046611913895733302422475861044290016682978686084400524488516766614943767236126657855 : Int) * 1099511627776 < ((294970088743 : Int)+1) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogK : Rat) * L2.lo))) = N3.frac (294970088743) 1099511627776 := root129_rdn_cert (294970088743 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 : Nat) := by decide +kernel
  have hInt117 : ((294970088764 : Int)-1) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 < (1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1099869050523153808590131904939225859312741518083995277741305698491180450801310488083571676166416007643864223519441308397575094352264195580668322006178777032078017 : Int) * 1099511627776 ≤ (294970088764 : Int) * 4099801492246952362548075272025615364436560086750394094491865251711131719708444814730274566599888221657089990300683127769816869900653850113694279356707614236868608 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogUp - q11EdgeS005G033082P06LogDown) / q11EdgeS005G033082P06LogDown)) + ((q11EdgeS005G033082P06LogK : Rat) * L2.hi))) = N3.frac (294970088764) 1099511627776 := root129_rup_cert (294970088764 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082P06LogPositive.lo = N3.frac (294970088743) (1099511627776) := by simp only [q11EdgeS005G033082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082P06LogPositive.hi = N3.frac (73742522191) (274877906944) := by simp only [q11EdgeS005G033082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (294970088743 : Int) * 1099511627776 = (294970088743 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogK : Rat) * L2.lo))) = q11EdgeS005G033082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (294970088764 : Int) * 274877906944 = (73742522191 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P06LogY * q11EdgeS005G033082P06LogP6) / ((1 : Rat) - (q11EdgeS005G033082P06LogY ^ 2))))) + ((q11EdgeS005G033082P06LogUp - q11EdgeS005G033082P06LogDown) / q11EdgeS005G033082P06LogDown)) + ((q11EdgeS005G033082P06LogK : Rat) * L2.hi))) = q11EdgeS005G033082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082P06LogValue : QI := ⟨((294970088743 : Rat) / 1099511627776), ((73742522191 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082P06LogValue_exact : logI q11EdgeS005G033082P06LogArgument = q11EdgeS005G033082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P06LogArgument q11EdgeS005G033082P06LogK q11EdgeS005G033082P06LogPositive q11EdgeS005G033082P06LogValue q11EdgeS005G033082P06LogK_exact q11EdgeS005G033082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P06LogArgument = N3.frac (51334800774918491823802669277720771664794124481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (51334800774918491823802669277720771664794124481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P06LogPositive.lo = N3.frac (294970088743) (1099511627776) := by simp only [q11EdgeS005G033082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P06LogPositive.hi = N3.frac (73742522191) (274877906944) := by simp only [q11EdgeS005G033082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P06LogValue.lo = N3.frac (294970088743) (1099511627776) := by simp only [q11EdgeS005G033082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P06LogValue.hi = N3.frac (73742522191) (274877906944) := by simp only [q11EdgeS005G033082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (294970088743 : Int) * 1099511627776 = (294970088743 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P06LogPositive.lo = q11EdgeS005G033082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (73742522191 : Int) * 274877906944 = (73742522191 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P06LogPositive.hi = q11EdgeS005G033082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P06AtanMagnitude : Rat := ((215106545786651083084191 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082P06AtanReduced : Rat := ((71161609977950000000000 : Rat) / 215106545786651083084191)
def q11EdgeS005G033082P06AtanRatio : Rat := ((69539894125148916915809 : Rat) / 931587793124554332336764)
def q11EdgeS005G033082P06AtanDown : Rat := ((82074843347 : Rat) / 1099511627776)
def q11EdgeS005G033082P06AtanUp : Rat := ((20518710837 : Rat) / 274877906944)
def q11EdgeS005G033082P06AtanIndex : Nat := 1
theorem q11EdgeS005G033082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P06AtanArgument = q11EdgeS005G033082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P06AtanArgument = N3.frac (-215106545786651083084191) (71161609977950000000000) := by simp only [q11EdgeS005G033082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-215106545786651083084191 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P06AtanArgument) = N3.frac (215106545786651083084191) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-215106545786651083084191) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082P06AtanMagnitude = N3.frac (215106545786651083084191) (71161609977950000000000) := by simp only [q11EdgeS005G033082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (215106545786651083084191 : Int) * 71161609977950000000000 = (215106545786651083084191 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P06AtanArgument) = q11EdgeS005G033082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P06AtanMagnitude = q11EdgeS005G033082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P06AtanMagnitude = N3.frac (215106545786651083084191) (71161609977950000000000) := by simp only [q11EdgeS005G033082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (215106545786651083084191 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (215106545786651083084191 : Int) = (71161609977950000000000 : Int) * 1 * (215106545786651083084191 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P06AtanMagnitude) = N3.frac (71161609977950000000000) (215106545786651083084191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P06AtanReduced = N3.frac (71161609977950000000000) (215106545786651083084191) := by simp only [q11EdgeS005G033082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 215106545786651083084191 = (71161609977950000000000 : Int) * 215106545786651083084191 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P06AtanMagnitude) = q11EdgeS005G033082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P06AtanIndex_exact : atIdx q11EdgeS005G033082P06AtanReduced = q11EdgeS005G033082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P06AtanReduced = N3.frac (71161609977950000000000) (215106545786651083084191) := by simp only [q11EdgeS005G033082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (215106545786651083084191 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 215106545786651083084191 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (215106545786651083084191 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (71161609977950000000000 : Int) * 8 < (3 : Int) * 215106545786651083084191 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082P06AtanIndex]
theorem q11EdgeS005G033082P06AtanRatio_exact : (q11EdgeS005G033082P06AtanReduced - (q11EdgeS005G033082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P06AtanReduced * ((q11EdgeS005G033082P06AtanIndex : Rat) / 4)) = q11EdgeS005G033082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P06AtanReduced = N3.frac (71161609977950000000000) (215106545786651083084191) := by simp only [q11EdgeS005G033082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (860426183146604332336764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 4 - (1 : Int) * 215106545786651083084191) * (860426183146604332336764 : Int) = (69539894125148916915809 : Int) * 215106545786651083084191 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P06AtanReduced - ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (69539894125148916915809) (860426183146604332336764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (215106545786651083084191 : Int) = (17790402494487500000000 : Int) * 215106545786651083084191 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P06AtanReduced * ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (17790402494487500000000) (215106545786651083084191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 215106545786651083084191 + (17790402494487500000000 : Int) * 1) * (215106545786651083084191 : Int) = (232896948281138583084191 : Int) * 1 * 215106545786651083084191 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P06AtanReduced * ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (232896948281138583084191) (215106545786651083084191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (860426183146604332336764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (215106545786651083084191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (931587793124554332336764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (232896948281138583084191 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (69539894125148916915809 : Int) * 215106545786651083084191 * (931587793124554332336764 : Int) = (69539894125148916915809 : Int) * 860426183146604332336764 * (232896948281138583084191 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P06AtanReduced - ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P06AtanReduced * ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (69539894125148916915809) (931587793124554332336764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P06AtanRatio = N3.frac (69539894125148916915809) (931587793124554332336764) := by simp only [q11EdgeS005G033082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (931587793124554332336764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (931587793124554332336764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (69539894125148916915809 : Int) * 931587793124554332336764 = (69539894125148916915809 : Int) * 931587793124554332336764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P06AtanReduced - ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P06AtanReduced * ((q11EdgeS005G033082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P06AtanDown_exact : rdn q11EdgeS005G033082P06AtanRatio = q11EdgeS005G033082P06AtanDown := by
  have hBridge1 : q11EdgeS005G033082P06AtanRatio = N3.frac (69539894125148916915809) (931587793124554332336764) := by simp only [q11EdgeS005G033082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (931587793124554332336764 : Nat) := by decide +kernel
  have hInt3 : (82074843347 : Int) * 931587793124554332336764 ≤ (69539894125148916915809 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (69539894125148916915809 : Int) * 1099511627776 < ((82074843347 : Int)+1) * 931587793124554332336764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P06AtanRatio) = N3.frac (82074843347) 1099511627776 := root129_rdn_cert (82074843347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82074843347 : Int) * 1099511627776 = (82074843347 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P06AtanRatio) = q11EdgeS005G033082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P06AtanUp_exact : rup q11EdgeS005G033082P06AtanRatio = q11EdgeS005G033082P06AtanUp := by
  have hBridge1 : q11EdgeS005G033082P06AtanRatio = N3.frac (69539894125148916915809) (931587793124554332336764) := by simp only [q11EdgeS005G033082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (931587793124554332336764 : Nat) := by decide +kernel
  have hInt3 : ((82074843348 : Int)-1) * 931587793124554332336764 < (69539894125148916915809 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (69539894125148916915809 : Int) * 1099511627776 ≤ (82074843348 : Int) * 931587793124554332336764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P06AtanRatio) = N3.frac (82074843348) 1099511627776 := root129_rup_cert (82074843348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P06AtanUp = N3.frac (20518710837) (274877906944) := by simp only [q11EdgeS005G033082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82074843348 : Int) * 274877906944 = (20518710837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P06AtanRatio) = q11EdgeS005G033082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P06AtanH0 : Rat := ((1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G033082P06AtanH1 : Rat := ((351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G033082P06AtanH2 : Rat := ((174224674755959223247305973612482320951662991770208142339260540538348521659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G033082P06AtanH3 : Rat := ((144064458847367958830681697032219698381812571776559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G033082P06AtanH4 : Rat := ((13237557496567009610306255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P06AtanP1 : Rat := ((6736279910434590162409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082P06AtanP2 : Rat := ((45377467031724650060427636415642680996683281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082P06AtanP3 : Rat := ((305675319552214693620865232020608139910362517795645475080124983929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082P06AtanP4 : Rat := ((2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082P06AtanP5 : Rat := ((13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082P06AtanP6 : Rat := ((93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082P06AtanH6_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 6 0 = q11EdgeS005G033082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P06AtanH5_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 5 1 = q11EdgeS005G033082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6736279910434590162409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH6)) = q11EdgeS005G033082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P06AtanDown ^ 2) 5 0 q11EdgeS005G033082P06AtanH6 q11EdgeS005G033082P06AtanH5 q11EdgeS005G033082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f990403d8765fb47 : q11EdgeS005G033082P06AtanH4 = N3.frac (13237557496567009610306255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanH4_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 4 2 = q11EdgeS005G033082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH4 = N3.frac (13237557496567009610306255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f990403d8765fb47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6736279910434590162409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6736279910434590162409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH5) = N3.frac (-6736279910434590162409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6736279910434590162409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13237557496567009610306255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH5)) = N3.frac (13237557496567009610306255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13237557496567009610306255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13237557496567009610306255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH5)) = q11EdgeS005G033082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P06AtanDown ^ 2) 4 1 q11EdgeS005G033082P06AtanH5 q11EdgeS005G033082P06AtanH4 q11EdgeS005G033082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4ca62b4782d7081 : q11EdgeS005G033082P06AtanH3 = N3.frac (144064458847367958830681697032219698381812571776559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanH3_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 3 3 = q11EdgeS005G033082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH3 = N3.frac (144064458847367958830681697032219698381812571776559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4ca62b4782d7081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P06AtanH4 = N3.frac (13237557496567009610306255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f990403d8765fb47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6736279910434590162409 : Int) * (13237557496567009610306255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-89171892627347153069014486670331509160678568295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH4) = N3.frac (-89171892627347153069014486670331509160678568295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-89171892627347153069014486670331509160678568295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144064458847367958830681697032219698381812571776559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH4)) = N3.frac (144064458847367958830681697032219698381812571776559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144064458847367958830681697032219698381812571776559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144064458847367958830681697032219698381812571776559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH4)) = q11EdgeS005G033082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P06AtanDown ^ 2) 3 2 q11EdgeS005G033082P06AtanH4 q11EdgeS005G033082P06AtanH3 q11EdgeS005G033082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fbae89edfda8fed : q11EdgeS005G033082P06AtanH2 = N3.frac (174224674755959223247305973612482320951662991770208142339260540538348521659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanH2_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 2 4 = q11EdgeS005G033082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH2 = N3.frac (174224674755959223247305973612482320951662991770208142339260540538348521659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fbae89edfda8fed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P06AtanH3 = N3.frac (144064458847367958830681697032219698381812571776559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4ca62b4782d7081
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6736279910434590162409 : Int) * (144064458847367958830681697032219698381812571776559 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-138636931420165076288095792213322423051582804095626902955694677924167233 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH3) = N3.frac (-138636931420165076288095792213322423051582804095626902955694677924167233) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-138636931420165076288095792213322423051582804095626902955694677924167233 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174224674755959223247305973612482320951662991770208142339260540538348521659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH3)) = N3.frac (174224674755959223247305973612482320951662991770208142339260540538348521659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174224674755959223247305973612482320951662991770208142339260540538348521659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174224674755959223247305973612482320951662991770208142339260540538348521659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH3)) = q11EdgeS005G033082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P06AtanDown ^ 2) 2 3 q11EdgeS005G033082P06AtanH3 q11EdgeS005G033082P06AtanH2 q11EdgeS005G033082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7dbd076cb92ef969 : q11EdgeS005G033082P06AtanH1 = N3.frac (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanH1_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 1 5 = q11EdgeS005G033082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH1 = N3.frac (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7dbd076cb92ef969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P06AtanH2 = N3.frac (174224674755959223247305973612482320951662991770208142339260540538348521659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fbae89edfda8fed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6736279910434590162409 : Int) * (174224674755959223247305973612482320951662991770208142339260540538348521659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1173626176460568598037879712940382975300824052844172928790430770471171158519247583010429864116531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH2) = N3.frac (-1173626176460568598037879712940382975300824052844172928790430770471171158519247583010429864116531) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1173626176460568598037879712940382975300824052844172928790430770471171158519247583010429864116531 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH2)) = N3.frac (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH2)) = q11EdgeS005G033082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P06AtanDown ^ 2) 1 4 q11EdgeS005G033082P06AtanH2 q11EdgeS005G033082P06AtanH1 q11EdgeS005G033082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e709e7d354fc5093 : q11EdgeS005G033082P06AtanH0 = N3.frac (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanH0_exact : hsum (-q11EdgeS005G033082P06AtanDown ^ 2) 0 6 = q11EdgeS005G033082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge8 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (-6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P06AtanH0 = N3.frac (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e709e7d354fc5093
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P06AtanH1 = N3.frac (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7dbd076cb92ef969
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6736279910434590162409 : Int) * (351264234750489594997140701805035715934145422136003534112471434520195083595286443170778314480418509 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2366214207803902902271963791694634841567725401395095742685550644383407563304203428196709525862569787181834546276599628181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH1) = N3.frac (-2366214207803902902271963791694634841567725401395095742685550644383407563304203428196709525862569787181834546276599628181) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2366214207803902902271963791694634841567725401395095742685550644383407563304203428196709525862569787181834546276599628181 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH1)) = N3.frac (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P06AtanDown ^ 2)) * q11EdgeS005G033082P06AtanH1)) = q11EdgeS005G033082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P06AtanDown ^ 2) 0 5 q11EdgeS005G033082P06AtanH1 q11EdgeS005G033082P06AtanH0 q11EdgeS005G033082P06AtanH1_exact hBridge33
theorem q11EdgeS005G033082P06AtanP0_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67038430edb45ec0 : q11EdgeS005G033082P06AtanP1 = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanP1_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP1 = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67038430edb45ec0
  have hBridge2 : q11EdgeS005G033082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge10 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6736279910434590162409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P06AtanP0 * (q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6736279910434590162409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6736279910434590162409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P06AtanP0 * (q11EdgeS005G033082P06AtanDown ^ 2)) = q11EdgeS005G033082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06AtanDown ^ 2) 0 q11EdgeS005G033082P06AtanP0 q11EdgeS005G033082P06AtanP1 q11EdgeS005G033082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dd301a87cc5b4a9 : q11EdgeS005G033082P06AtanP2 = N3.frac (45377467031724650060427636415642680996683281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanP2_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP2 = N3.frac (45377467031724650060427636415642680996683281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dd301a87cc5b4a9
  have hBridge2 : q11EdgeS005G033082P06AtanP1 = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67038430edb45ec0
  have hBridge3 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge10 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6736279910434590162409 : Int) * (6736279910434590162409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (45377467031724650060427636415642680996683281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P06AtanP1 * (q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (45377467031724650060427636415642680996683281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45377467031724650060427636415642680996683281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (45377467031724650060427636415642680996683281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P06AtanP1 * (q11EdgeS005G033082P06AtanDown ^ 2)) = q11EdgeS005G033082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06AtanDown ^ 2) 1 q11EdgeS005G033082P06AtanP1 q11EdgeS005G033082P06AtanP2 q11EdgeS005G033082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9208e7ebe7f614c6 : q11EdgeS005G033082P06AtanP3 = N3.frac (305675319552214693620865232020608139910362517795645475080124983929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanP3_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP3 = N3.frac (305675319552214693620865232020608139910362517795645475080124983929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9208e7ebe7f614c6
  have hBridge2 : q11EdgeS005G033082P06AtanP2 = N3.frac (45377467031724650060427636415642680996683281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dd301a87cc5b4a9
  have hBridge3 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge10 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45377467031724650060427636415642680996683281 : Int) * (6736279910434590162409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (305675319552214693620865232020608139910362517795645475080124983929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P06AtanP2 * (q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (305675319552214693620865232020608139910362517795645475080124983929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305675319552214693620865232020608139910362517795645475080124983929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (305675319552214693620865232020608139910362517795645475080124983929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P06AtanP2 * (q11EdgeS005G033082P06AtanDown ^ 2)) = q11EdgeS005G033082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06AtanDown ^ 2) 2 q11EdgeS005G033082P06AtanP2 q11EdgeS005G033082P06AtanP3 q11EdgeS005G033082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7728b068f76932d : q11EdgeS005G033082P06AtanP4 = N3.frac (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanP4_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP4 = N3.frac (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7728b068f76932d
  have hBridge2 : q11EdgeS005G033082P06AtanP3 = N3.frac (305675319552214693620865232020608139910362517795645475080124983929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9208e7ebe7f614c6
  have hBridge3 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge10 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305675319552214693620865232020608139910362517795645475080124983929 : Int) * (6736279910434590162409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P06AtanP3 * (q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P06AtanP3 * (q11EdgeS005G033082P06AtanDown ^ 2)) = q11EdgeS005G033082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06AtanDown ^ 2) 3 q11EdgeS005G033082P06AtanP3 q11EdgeS005G033082P06AtanP4 q11EdgeS005G033082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a30e8fe1ae690a0 : q11EdgeS005G033082P06AtanP5 = N3.frac (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanP5_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP5 = N3.frac (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a30e8fe1ae690a0
  have hBridge2 : q11EdgeS005G033082P06AtanP4 = N3.frac (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7728b068f76932d
  have hBridge3 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge10 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2059114514215257523413659576134239316315581788202415940575527289218053045443722624924961 : Int) * (6736279910434590162409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P06AtanP4 * (q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P06AtanP4 * (q11EdgeS005G033082P06AtanDown ^ 2)) = q11EdgeS005G033082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06AtanDown ^ 2) 4 q11EdgeS005G033082P06AtanP4 q11EdgeS005G033082P06AtanP5 q11EdgeS005G033082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_add0479bdba17354 : q11EdgeS005G033082P06AtanP6 = N3.frac (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanP6_exact : (q11EdgeS005G033082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P06AtanP6 = N3.frac (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_add0479bdba17354
  have hBridge2 : q11EdgeS005G033082P06AtanP5 = N3.frac (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a30e8fe1ae690a0
  have hBridge3 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82074843347 : Int) * (82074843347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6736279910434590162409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P06AtanDown ^ 2) = (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanDown) := pow_two q11EdgeS005G033082P06AtanDown
  have hBridge10 : (q11EdgeS005G033082P06AtanDown ^ 2) = N3.frac (6736279910434590162409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13870771735392519581599327528578293204910005984693071326794888899797219236888950941528644514869196592427991049 : Int) * (6736279910434590162409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P06AtanP5 * (q11EdgeS005G033082P06AtanDown ^ 2)) = N3.frac (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P06AtanP5 * (q11EdgeS005G033082P06AtanDown ^ 2)) = q11EdgeS005G033082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P06AtanDown ^ 2) 5 q11EdgeS005G033082P06AtanP5 q11EdgeS005G033082P06AtanP6 q11EdgeS005G033082P06AtanP5_exact hBridge19
def q11EdgeS005G033082P06AtanSeries : QI := ⟨((1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539 : Rat) / (6435 * 2 ^ 520)), ((1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G033082P06AtanShifted : QI := ⟨((672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307 : Rat) / (613689422607421875 * 2 ^ 520)), ((672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G033082P06AtanPositive : QI := ⟨((2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411 : Rat) / (613689422607421875 * 2 ^ 520)), ((2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G033082P06AtanValue : QI := ⟨((-343957257539 : Rat) / 274877906944), ((-687914515077 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ec96ce4ea5cb8c39 : q11EdgeS005G033082P06AtanSeries.lo = N3.frac (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d86a255256e27b0f : q11EdgeS005G033082P06AtanSeries.hi = N3.frac (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanSeries_exact : atser q11EdgeS005G033082P06AtanRatio = q11EdgeS005G033082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P06AtanRatio q11EdgeS005G033082P06AtanDown q11EdgeS005G033082P06AtanUp q11EdgeS005G033082P06AtanH0 q11EdgeS005G033082P06AtanP6 q11EdgeS005G033082P06AtanSeries
    q11EdgeS005G033082P06AtanDown_exact q11EdgeS005G033082P06AtanUp_exact q11EdgeS005G033082P06AtanH0_exact q11EdgeS005G033082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P06AtanDown = N3.frac (82074843347) (1099511627776) := by simp only [q11EdgeS005G033082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P06AtanUp = N3.frac (20518710837) (274877906944) := by simp only [q11EdgeS005G033082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P06AtanH0 = N3.frac (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e709e7d354fc5093
  have hBridge7 : q11EdgeS005G033082P06AtanP6 = N3.frac (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_add0479bdba17354
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82074843347 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (82074843347 : Int) * (1275847475445215848977408026349796242951636642049070543108490830843237165335032187913477740347805656773590235580233409592939 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (104714981681831519885422373904759974865624730293442577912581595367044566259241105594201352329017690574892868032016482742036155462326833 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanH0) = N3.frac (104714981681831519885422373904759974865624730293442577912581595367044566259241105594201352329017690574892868032016482742036155462326833) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82074843347 : Int) * (93437400983348566563031557558602871856934811705461564512002378622314822899714555963721140968621632365855765387533155599622508277041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) = N3.frac (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) / (13 : Rat)) = N3.frac (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((104714981681831519885422373904759974865624730293442577912581595367044566259241105594201352329017690574892868032016482742036155462326833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanH0) - ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) / (13 : Rat))) = N3.frac (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((104714981681831519885422373904759974865624730293442577912581595367044566259241105594201352329017690574892868032016482742036155462326833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7668860048459157356157817288039744479842239666316699811652129726717870768010120471738077260191724318943036935778568492607593219173350951696227 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1645704385723311450869405153341841834197067384238358943534546413992065309056674024555497759579737851541728128533270665462206685127668831099472938668391812700269 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanH0) + ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) / (13 : Rat))) = N3.frac (1645704385723311450869405153341841834197067384238358943534546413992065309056674024555497759579737851541728128533270665462206685127668831099472938668391812700269) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((20518710837 : Int) * 1099511627776 - (82074843347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P06AtanUp - q11EdgeS005G033082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1645704385723311450869405153341841834197067384238358943534546413992065309056674024555497759579737851541728128533270665462206685127668831099472938668391812700269 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanH0) + ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P06AtanUp - q11EdgeS005G033082P06AtanDown)) = N3.frac (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P06AtanSeries.lo = N3.frac (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec96ce4ea5cb8c39
  have hBridge52 : q11EdgeS005G033082P06AtanSeries.hi = N3.frac (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d86a255256e27b0f
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanH0) - ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) / (13 : Rat))) = q11EdgeS005G033082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanH0) + ((q11EdgeS005G033082P06AtanDown * q11EdgeS005G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P06AtanUp - q11EdgeS005G033082P06AtanDown)) = q11EdgeS005G033082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3313e86659bebed2 : q11EdgeS005G033082P06AtanShifted.lo = N3.frac (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_752342119c86c8ce : q11EdgeS005G033082P06AtanShifted.hi = N3.frac (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanShifted_exact : atanS q11EdgeS005G033082P06AtanReduced = q11EdgeS005G033082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P06AtanReduced q11EdgeS005G033082P06AtanRatio q11EdgeS005G033082P06AtanIndex q11EdgeS005G033082P06AtanSeries q11EdgeS005G033082P06AtanShifted
    q11EdgeS005G033082P06AtanIndex_exact q11EdgeS005G033082P06AtanRatio_exact q11EdgeS005G033082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P06AtanSeries.lo = N3.frac (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec96ce4ea5cb8c39
  have hBridge9 : q11EdgeS005G033082P06AtanSeries.hi = N3.frac (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d86a255256e27b0f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1645704385723303858697957178776059237957952224891323899717276760459251773448244573863437429560470830845240538726194911855640264344861149582185957050949633435539 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082P06AtanSeries.lo) = N3.frac (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1645704385743399902790688563350782412370786409415851172582595503347843984091863291694802951345212021314941699367684151763972936746001038822969158784337789982829 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082P06AtanSeries.hi) = N3.frac (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P06AtanShifted.lo = N3.frac (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3313e86659bebed2
  have hBridge21 : q11EdgeS005G033082P06AtanShifted.hi = N3.frac (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_752342119c86c8ce
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082P06AtanSeries.lo) = q11EdgeS005G033082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082P06AtanSeries.hi) = q11EdgeS005G033082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c253b4baf31db72 : q11EdgeS005G033082P06AtanPositive.lo = N3.frac (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_779c8e8ffb52689e : q11EdgeS005G033082P06AtanPositive.hi = N3.frac (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P06AtanPositive_exact : atanP q11EdgeS005G033082P06AtanMagnitude = q11EdgeS005G033082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P06AtanMagnitude q11EdgeS005G033082P06AtanReduced q11EdgeS005G033082P06AtanShifted q11EdgeS005G033082P06AtanPositive
    q11EdgeS005G033082P06AtanReduced_exact q11EdgeS005G033082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P06AtanMagnitude = N3.frac (215106545786651083084191) (71161609977950000000000) := by simp only [q11EdgeS005G033082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (215106545786651083084191 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P06AtanShifted.lo = N3.frac (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3313e86659bebed2
  have hBridge24 : q11EdgeS005G033082P06AtanShifted.hi = N3.frac (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_752342119c86c8ce
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (672976235709846156795551165375730938348565081727859886993590294963134351845891788440443788683653369137221483006554509567751561566096312377809763833935734252385005117259893469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P06AtanShifted.hi) = N3.frac (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (672976235707929648680077765496498183838759143372736744921060734965097549463129633843044602342376713256759806224981624057343963627087211600922625302616465725332706202154710307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P06AtanShifted.lo) = N3.frac (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P06AtanPositive.lo = N3.frac (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c253b4baf31db72
  have hBridge46 : q11EdgeS005G033082P06AtanPositive.hi = N3.frac (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_779c8e8ffb52689e
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P06AtanShifted.hi) = q11EdgeS005G033082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P06AtanShifted.lo) = q11EdgeS005G033082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P06AtanValue_exact : atanI q11EdgeS005G033082P06AtanArgument = q11EdgeS005G033082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P06AtanArgument q11EdgeS005G033082P06AtanMagnitude q11EdgeS005G033082P06AtanPositive q11EdgeS005G033082P06AtanValue
    q11EdgeS005G033082P06AtanMagnitude_exact q11EdgeS005G033082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P06AtanArgument = N3.frac (-215106545786651083084191) (71161609977950000000000) := by simp only [q11EdgeS005G033082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-215106545786651083084191 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P06AtanPositive.lo = N3.frac (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c253b4baf31db72
  have hBridge10 : q11EdgeS005G033082P06AtanPositive.hi = N3.frac (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_779c8e8ffb52689e
  have hBridge11 : (-q11EdgeS005G033082P06AtanPositive.hi) = N3.frac (-2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1375829030156 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1483651053427483640337133111489489378607746047979959441173759235381674064486095301150123179463903858818193932098914157426427546914149751211996583007030076283811838793793667072 rfl
  have hInt14 : (-2635791332643569912755164172765178860760784410752795563620879500342705604951990235077891272104682091621673804725341700341178902201912083699992927217264912547314224011384965853 : Int) * 1099511627776 < ((-1375829030156 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 622775802753683653016354458419070675843663108648752750858738759988188033500312774917261124947815466308401649137170748268003757673127499217820324496733379716188161206206332927 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P06AtanPositive.hi)) = N3.frac (-1375829030156) 1099511627776 := root129_rdn_cert (-1375829030156 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P06AtanPositive.lo) = N3.frac (-2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-1375829030154 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1484447166516592528182000759988187677652612085176534398968894605838008814837898467886190418329615972216601566300268274860718190047214462418680897835693609589577543262157144063 rfl
  have hInt19 : (-2635791332641653404629158638605040269784211034548129621276092894561525241609065590503642775273473395360875206421710218205138326356722558394633632163009257768112840558760965411 : Int) * 1099511627776 ≤ (-1375829030154 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 621979689664574765171486809920372376798797071452177793063603389531853283148509608181193886082103352909994014935816630833713114540062788011136009668069846410422456737842855936 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P06AtanPositive.lo)) = N3.frac (-1375829030154) 1099511627776 := root129_rup_cert (-1375829030154 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P06AtanValue.lo = N3.frac (-343957257539) (274877906944) := by simp only [q11EdgeS005G033082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P06AtanValue.hi = N3.frac (-687914515077) (549755813888) := by simp only [q11EdgeS005G033082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1375829030156 : Int) * 274877906944 = (-343957257539 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P06AtanPositive.hi)) = q11EdgeS005G033082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1375829030154 : Int) * 549755813888 = (-687914515077 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P06AtanPositive.lo)) = q11EdgeS005G033082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P06 : EV := ⟨⟨((67430944411 : Rat) / 137438953472), ((539447555301 : Rat) / 1099511627776)⟩, ⟨((294970088743 : Rat) / 2199023255552), ((73742522191 : Rat) / 549755813888)⟩, ⟨((-343957257539 : Rat) / 274877906944), ((-687914515077 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G033082P06AtU_exact : edge q11EdgeS005G033082P06U q11EdgeS005G033082Y = q11EdgeS005G033082P06 := by
  refine q11Edge082_exact q11EdgeS005G033082P06U q11EdgeS005G033082Y q11EdgeS005G033082P06LogArgument q11EdgeS005G033082P06AtanArgument q11EdgeS005G033082P06LogValue q11EdgeS005G033082P06AtanValue q11EdgeS005G033082P06
    q11EdgeS005G033082P06LogArgument_exact q11EdgeS005G033082P06AtanArgument_exact q11EdgeS005G033082P06LogValue_exact q11EdgeS005G033082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P06U = N3.frac (-215106545786651083084191) (198130364968397742205000) := by simp only [q11EdgeS005G033082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-215106545786651083084191 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P06LogValue.lo = N3.frac (294970088743) (1099511627776) := by simp only [q11EdgeS005G033082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P06LogValue.hi = N3.frac (73742522191) (274877906944) := by simp only [q11EdgeS005G033082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (294970088743 : Int) * (2199023255552 : Int) = (294970088743 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) = N3.frac (294970088743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (73742522191 : Int) * (549755813888 : Int) = (73742522191 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) = N3.frac (73742522191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P06AtanValue.lo = N3.frac (-343957257539) (274877906944) := by simp only [q11EdgeS005G033082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P06AtanValue.hi = N3.frac (-687914515077) (549755813888) := by simp only [q11EdgeS005G033082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((73742522191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-476013291697 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) - (1 : Rat)) = N3.frac (-476013291697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-215106545786651083084191 : Int) * (-476013291697 : Int) * (108923320049127984165211382743040000 : Int) = (102393574925475228340915992892262127 : Int) * 198130364968397742205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) - (1 : Rat))) = N3.frac (102393574925475228340915992892262127) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (85096343788381237629071392768 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-343957257539 : Int) * (85096343788381237629071392768 : Int) = (-38244612828243156658226640625 : Int) * 39626072993679548441 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.lo) = N3.frac (-38244612828243156658226640625) (85096343788381237629071392768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (85096343788381237629071392768 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((102393574925475228340915992892262127 : Int) * 85096343788381237629071392768 + (-38244612828243156658226640625 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (53440470505323987818385892892262127 : Int) * 108923320049127984165211382743040000 * 85096343788381237629071392768 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.lo)) = N3.frac (53440470505323987818385892892262127) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((294970088743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1904053166809 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1904053166809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-215106545786651083084191 : Int) * (-1904053166809 : Int) * (435693280196511936660845530972160000 : Int) = (409574299706418150825183644313816519 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) - (1 : Rat))) = N3.frac (409574299706418150825183644313816519) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-687914515077 : Int) * (170192687576762475258142785536 : Int) = (-76489225656375123300862734375 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.hi) = N3.frac (-76489225656375123300862734375) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((409574299706418150825183644313816519 : Int) * 170192687576762475258142785536 + (-76489225656375123300862734375 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (213761882026097835174975044313816519 : Int) * 435693280196511936660845530972160000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.hi)) = N3.frac (213761882026097835174975044313816519) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt79 : (539447555288 : Int) * 108923320049127984165211382743040000 ≤ (53440470505323987818385892892262127 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (53440470505323987818385892892262127 : Int) * 1099511627776 < ((539447555288 : Int)+1) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.lo))) = N3.frac (539447555288) 1099511627776 := root129_rdn_cert (539447555288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt83 : ((539447555301 : Int)-1) * 435693280196511936660845530972160000 < (213761882026097835174975044313816519 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (213761882026097835174975044313816519 : Int) * 1099511627776 ≤ (539447555301 : Int) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.hi))) = N3.frac (539447555301) 1099511627776 := root129_rup_cert (539447555301 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P06.g.lo = N3.frac (67430944411) (137438953472) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (539447555288 : Int) * 137438953472 = (67430944411 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.lo))) = q11EdgeS005G033082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P06.g.hi = N3.frac (539447555301) (1099511627776) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (539447555301 : Int) * 1099511627776 = (539447555301 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P06AtanValue.hi))) = q11EdgeS005G033082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P06.l.lo = N3.frac (294970088743) (2199023255552) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (294970088743 : Int) * 2199023255552 = (294970088743 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.lo) = q11EdgeS005G033082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P06.l.hi = N3.frac (73742522191) (549755813888) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (73742522191 : Int) * 549755813888 = (73742522191 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P06LogValue.hi) = q11EdgeS005G033082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P06.a.lo = N3.frac (-343957257539) (274877906944) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-343957257539 : Int) * 274877906944 = (-343957257539 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P06AtanValue.lo = q11EdgeS005G033082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P06.a.hi = N3.frac (-687914515077) (549755813888) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-687914515077 : Int) * 549755813888 = (-687914515077 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P06AtanValue.hi = q11EdgeS005G033082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P06_exact : edge (q11EdgeS005G033082X - pinnedEdge 6) q11EdgeS005G033082Y = q11EdgeS005G033082P06 := by
  rw [q11EdgeS005G033082P06U_exact]
  exact q11EdgeS005G033082P06AtU_exact

end Li2Lean.P0.Q11Data
end
