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

def q11EdgeS005G033082F01U : Rat := ((280219366634343272428309 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082F01LogArgument : Rat := ((83586868171606368654329646639243849157544599481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082F01AtanArgument : Rat := ((280219366634343272428309 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082F01U_exact : q11EdgeS005G033082X + frequencyEdge 1 = q11EdgeS005G033082F01U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 2 + (3 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (280219366634343272428309 : Int) * 198130364968397742205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X + frequencyEdge 1) = N3.frac (280219366634343272428309) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082F01U = N3.frac (280219366634343272428309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (280219366634343272428309 : Int) * 198130364968397742205000 = (280219366634343272428309 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X + frequencyEdge 1) = q11EdgeS005G033082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082F01LogArgument_exact : q11EdgeS005G033082F01U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082F01LogArgument := by
  have hBridge1 : q11EdgeS005G033082F01U = N3.frac (280219366634343272428309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280219366634343272428309 : Int) * (280219366634343272428309 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (78522893436952495654843444139243849157544599481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01U * q11EdgeS005G033082F01U) = N3.frac (78522893436952495654843444139243849157544599481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01U ^ 2) = (q11EdgeS005G033082F01U * q11EdgeS005G033082F01U) := pow_two q11EdgeS005G033082F01U
  have hBridge8 : (q11EdgeS005G033082F01U ^ 2) = N3.frac (78522893436952495654843444139243849157544599481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78522893436952495654843444139243849157544599481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (83586868171606368654329646639243849157544599481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082F01U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (83586868171606368654329646639243849157544599481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082F01LogArgument = N3.frac (83586868171606368654329646639243849157544599481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83586868171606368654329646639243849157544599481 : Int) * 39255641522510491257503812347741638262025000000 = (83586868171606368654329646639243849157544599481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082F01U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082F01AtanArgument_exact : q11EdgeS005G033082F01U / q11EdgeS005G033082Y = q11EdgeS005G033082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G033082F01U = N3.frac (280219366634343272428309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280219366634343272428309 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (280219366634343272428309 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01U / q11EdgeS005G033082Y) = N3.frac (280219366634343272428309) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082F01AtanArgument = N3.frac (280219366634343272428309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (280219366634343272428309 : Int) * 71161609977950000000000 = (280219366634343272428309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F01U / q11EdgeS005G033082Y) = q11EdgeS005G033082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082F01LogK : Int := 1
def q11EdgeS005G033082F01LogDown : Rat := ((1170592683237 : Rat) / 1099511627776)
def q11EdgeS005G033082F01LogUp : Rat := ((585296341619 : Rat) / 549755813888)
def q11EdgeS005G033082F01LogY : Rat := ((71081055461 : Rat) / 2270104311013)
theorem q11EdgeS005G033082F01LogK_exact : logRed q11EdgeS005G033082F01LogArgument = q11EdgeS005G033082F01LogK := by
  have hBridge1 : q11EdgeS005G033082F01LogArgument = N3.frac (83586868171606368654329646639243849157544599481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8326856377255647009269497490892910447719361079 : Int) * 83586868171606368654329646639243849157544599481 + (17730339367666400374503177253333742767709974331 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082F01LogArgument.num = (83586868171606368654329646639243849157544599481 : Int) ∧ q11EdgeS005G033082F01LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-8326856377255647009269497490892910447719361079) (17730339367666400374503177253333742767709974331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 83586868171606368654329646639243849157544599481 := by decide +kernel
  have hInt6 : (83586868171606368654329646639243849157544599481 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 83586868171606368654329646639243849157544599481 = 155 := N3.log2 hInt5 hInt6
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
  have hInt21 : (83586868171606368654329646639243849157544599481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (83586868171606368654329646639243849157544599481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F01LogArgument / pow2z (1 : Int)) = N3.frac (83586868171606368654329646639243849157544599481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (83586868171606368654329646639243849157544599481 : Int) * 3 ≤ (4 : Int) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (78511283045020982515007624695483276524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 78511283045020982515007624695483276524050000000 ≤ (83586868171606368654329646639243849157544599481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (155 : Int) - 154 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 83586868171606368654329646639243849157544599481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G033082F01LogDown_exact : rdn (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK) = q11EdgeS005G033082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogArgument = N3.frac (83586868171606368654329646639243849157544599481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78511283045020982515007624695483276524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83586868171606368654329646639243849157544599481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (83586868171606368654329646639243849157544599481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK) = N3.frac (83586868171606368654329646639243849157544599481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78511283045020982515007624695483276524050000000 : Nat) := by decide +kernel
  have hInt17 : (1170592683237 : Int) * 78511283045020982515007624695483276524050000000 ≤ (83586868171606368654329646639243849157544599481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (83586868171606368654329646639243849157544599481 : Int) * 1099511627776 < ((1170592683237 : Int)+1) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK)) = N3.frac (1170592683237) 1099511627776 := root129_rdn_cert (1170592683237 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F01LogDown = N3.frac (1170592683237) (1099511627776) := by simp only [q11EdgeS005G033082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1170592683237 : Int) * 1099511627776 = (1170592683237 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK)) = q11EdgeS005G033082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F01LogUp_exact : rup (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK) = q11EdgeS005G033082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogArgument = N3.frac (83586868171606368654329646639243849157544599481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78511283045020982515007624695483276524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83586868171606368654329646639243849157544599481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (83586868171606368654329646639243849157544599481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK) = N3.frac (83586868171606368654329646639243849157544599481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78511283045020982515007624695483276524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1170592683238 : Int)-1) * 78511283045020982515007624695483276524050000000 < (83586868171606368654329646639243849157544599481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (83586868171606368654329646639243849157544599481 : Int) * 1099511627776 ≤ (1170592683238 : Int) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK)) = N3.frac (1170592683238) 1099511627776 := root129_rup_cert (1170592683238 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F01LogUp = N3.frac (585296341619) (549755813888) := by simp only [q11EdgeS005G033082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1170592683238 : Int) * 549755813888 = (585296341619 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082F01LogArgument / pow2z q11EdgeS005G033082F01LogK)) = q11EdgeS005G033082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F01LogY_exact : logCoordinate q11EdgeS005G033082F01LogDown = q11EdgeS005G033082F01LogY := by
  have hBridge1 : q11EdgeS005G033082F01LogDown = N3.frac (1170592683237) (1099511627776) := by simp only [q11EdgeS005G033082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1170592683237 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71081055461 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082F01LogDown - (1 : Rat)) = N3.frac (71081055461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1170592683237 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2270104311013 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F01LogDown + (1 : Rat)) = N3.frac (2270104311013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71081055461 : Int) * 1099511627776 * (2270104311013 : Int) = (71081055461 : Int) * 1099511627776 * (2270104311013 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082F01LogDown - (1 : Rat)) / (q11EdgeS005G033082F01LogDown + (1 : Rat))) = N3.frac (71081055461) (2270104311013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082F01LogDown = ((q11EdgeS005G033082F01LogDown - (1 : Rat)) / (q11EdgeS005G033082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082F01LogDown = N3.frac (71081055461) (2270104311013) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71081055461 : Int) * 2270104311013 = (71081055461 : Int) * 2270104311013 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082F01LogDown = q11EdgeS005G033082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082F01LogH0 : Rat := ((1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076 : Rat) / 1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255)
def q11EdgeS005G033082F01LogH1 : Rat := ((116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301 : Rat) / 349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895)
def q11EdgeS005G033082F01LogH2 : Rat := ((13558584118865048777589988622583926861291908718938430887815494929720316730016 : Rat) / 67745441823633776589305169244348796274629077710415049857176472741307859580455)
def q11EdgeS005G033082F01LogH3 : Rat := ((375882166473509808335742348020624979143943489728585 : Rat) / 2629168669187622885569504269541150584497182130559539)
def q11EdgeS005G033082F01LogH4 : Rat := ((56732582059686929585250548 : Rat) / 510183984705100935875530731)
def q11EdgeS005G033082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F01LogP1 : Rat := ((5052516445449757922521 : Rat) / 5153373582879807433086169)
def q11EdgeS005G033082F01LogP2 : Rat := ((25527922431540256624815058904560405838995441 : Rat) / 26557259284723463490601053227688389742395779096561)
def q11EdgeS005G033082F01LogP3 : Rat := ((128980247903522918635485060864691164226149818075426472553750226761 : Rat) / 136859478431583387049101352008785447019452682243262726984194894426884564809)
def q11EdgeS005G033082F01LogP4 : Rat := ((651674823670736208183517264093284304144452392764468479766270071909293512140560018784481 : Rat) / 705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721)
def q11EdgeS005G033082F01LogP5 : Rat := ((3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601 : Rat) / 3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849)
def q11EdgeS005G033082F01LogP6 : Rat := ((16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121 : Rat) / 18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481)
theorem q11EdgeS005G033082F01LogH6_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 6 0 = q11EdgeS005G033082F01LogH6 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082F01LogH5_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 5 1 = q11EdgeS005G033082F01LogH5 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5052516445449757922521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5153373582879807433086169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH6)) = q11EdgeS005G033082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 5 0 q11EdgeS005G033082F01LogH6 q11EdgeS005G033082F01LogH5 q11EdgeS005G033082F01LogH6_exact hBridge32
theorem q11EdgeS005G033082F01LogH4_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 4 2 = q11EdgeS005G033082F01LogH4 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH4 = N3.frac (56732582059686929585250548) (510183984705100935875530731) := by simp only [q11EdgeS005G033082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56687109411677881763947859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5052516445449757922521 : Int) * (1 : Int) * (56687109411677881763947859 : Int) = (5052516445449757922521 : Int) * 5153373582879807433086169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH5) = N3.frac (5052516445449757922521) (56687109411677881763947859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56687109411677881763947859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (510183984705100935875530731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56687109411677881763947859 + (5052516445449757922521 : Int) * 9) * (510183984705100935875530731 : Int) = (56732582059686929585250548 : Int) * 9 * 56687109411677881763947859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH5)) = N3.frac (56732582059686929585250548) (510183984705100935875530731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510183984705100935875530731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (510183984705100935875530731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56732582059686929585250548 : Int) * 510183984705100935875530731 = (56732582059686929585250548 : Int) * 510183984705100935875530731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH5)) = q11EdgeS005G033082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 4 1 q11EdgeS005G033082F01LogH5 q11EdgeS005G033082F01LogH4 q11EdgeS005G033082F01LogH5_exact hBridge32
theorem q11EdgeS005G033082F01LogH3_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 3 3 = q11EdgeS005G033082F01LogH3 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH3 = N3.frac (375882166473509808335742348020624979143943489728585) (2629168669187622885569504269541150584497182130559539) := by simp only [q11EdgeS005G033082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F01LogH4 = N3.frac (56732582059686929585250548) (510183984705100935875530731) := by simp only [q11EdgeS005G033082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (510183984705100935875530731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2629168669187622885569504269541150584497182130559539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5052516445449757922521 : Int) * (56732582059686929585250548 : Int) * (2629168669187622885569504269541150584497182130559539 : Int) = (286642303849396111527452371889181358631756791508 : Int) * 5153373582879807433086169 * 510183984705100935875530731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH4) = N3.frac (286642303849396111527452371889181358631756791508) (2629168669187622885569504269541150584497182130559539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2629168669187622885569504269541150584497182130559539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2629168669187622885569504269541150584497182130559539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2629168669187622885569504269541150584497182130559539 + (286642303849396111527452371889181358631756791508 : Int) * 7) * (2629168669187622885569504269541150584497182130559539 : Int) = (375882166473509808335742348020624979143943489728585 : Int) * 7 * 2629168669187622885569504269541150584497182130559539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH4)) = N3.frac (375882166473509808335742348020624979143943489728585) (2629168669187622885569504269541150584497182130559539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2629168669187622885569504269541150584497182130559539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2629168669187622885569504269541150584497182130559539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (375882166473509808335742348020624979143943489728585 : Int) * 2629168669187622885569504269541150584497182130559539 = (375882166473509808335742348020624979143943489728585 : Int) * 2629168669187622885569504269541150584497182130559539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH4)) = q11EdgeS005G033082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 3 2 q11EdgeS005G033082F01LogH4 q11EdgeS005G033082F01LogH3 q11EdgeS005G033082F01LogH4_exact hBridge32
theorem q11EdgeS005G033082F01LogH2_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 2 4 = q11EdgeS005G033082F01LogH2 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH2 = N3.frac (13558584118865048777589988622583926861291908718938430887815494929720316730016) (67745441823633776589305169244348796274629077710415049857176472741307859580455) := by simp only [q11EdgeS005G033082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F01LogH3 = N3.frac (375882166473509808335742348020624979143943489728585) (2629168669187622885569504269541150584497182130559539) := by simp only [q11EdgeS005G033082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2629168669187622885569504269541150584497182130559539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13549088364726755317861033848869759254925815542083009971435294548261571916091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5052516445449757922521 : Int) * (375882166473509808335742348020624979143943489728585 : Int) * (13549088364726755317861033848869759254925815542083009971435294548261571916091 : Int) = (1899150827658691945790954742833521273218635371084183276040076291748962785 : Int) * 5153373582879807433086169 * 2629168669187622885569504269541150584497182130559539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH3) = N3.frac (1899150827658691945790954742833521273218635371084183276040076291748962785) (13549088364726755317861033848869759254925815542083009971435294548261571916091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13549088364726755317861033848869759254925815542083009971435294548261571916091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67745441823633776589305169244348796274629077710415049857176472741307859580455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13549088364726755317861033848869759254925815542083009971435294548261571916091 + (1899150827658691945790954742833521273218635371084183276040076291748962785 : Int) * 5) * (67745441823633776589305169244348796274629077710415049857176472741307859580455 : Int) = (13558584118865048777589988622583926861291908718938430887815494929720316730016 : Int) * 5 * 13549088364726755317861033848869759254925815542083009971435294548261571916091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH3)) = N3.frac (13558584118865048777589988622583926861291908718938430887815494929720316730016) (67745441823633776589305169244348796274629077710415049857176472741307859580455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67745441823633776589305169244348796274629077710415049857176472741307859580455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67745441823633776589305169244348796274629077710415049857176472741307859580455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13558584118865048777589988622583926861291908718938430887815494929720316730016 : Int) * 67745441823633776589305169244348796274629077710415049857176472741307859580455 = (13558584118865048777589988622583926861291908718938430887815494929720316730016 : Int) * 67745441823633776589305169244348796274629077710415049857176472741307859580455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH3)) = q11EdgeS005G033082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 2 3 q11EdgeS005G033082F01LogH3 q11EdgeS005G033082F01LogH2 q11EdgeS005G033082F01LogH3_exact hBridge32
theorem q11EdgeS005G033082F01LogH1_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 1 5 = q11EdgeS005G033082F01LogH1 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH1 = N3.frac (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301) (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895) := by simp only [q11EdgeS005G033082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F01LogH2 = N3.frac (13558584118865048777589988622583926861291908718938430887815494929720316730016) (67745441823633776589305169244348796274629077710415049857176472741307859580455) := by simp only [q11EdgeS005G033082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67745441823633776589305169244348796274629077710415049857176472741307859580455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5052516445449757922521 : Int) * (13558584118865048777589988622583926861291908718938430887815494929720316730016 : Int) * (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) = (68504969237579574310127532645534392723375976035976161998760253422837454140558883665178116203090336 : Int) * 5153373582879807433086169 * 67745441823633776589305169244348796274629077710415049857176472741307859580455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH2) = N3.frac (68504969237579574310127532645534392723375976035976161998760253422837454140558883665178116203090336) (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 + (68504969237579574310127532645534392723375976035976161998760253422837454140558883665178116203090336 : Int) * 3) * (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) = (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301 : Int) * 3 * 349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH2)) = N3.frac (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301) (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301 : Int) * 349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 = (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301 : Int) * 349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH2)) = q11EdgeS005G033082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 1 4 q11EdgeS005G033082F01LogH2 q11EdgeS005G033082F01LogH1 q11EdgeS005G033082F01LogH2_exact hBridge32
theorem q11EdgeS005G033082F01LogH0_exact : hsum (q11EdgeS005G033082F01LogY ^ 2) 0 6 = q11EdgeS005G033082F01LogH0 := by
  have hBridge1 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge8 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F01LogH0 = N3.frac (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076) (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255) := by simp only [q11EdgeS005G033082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F01LogH1 = N3.frac (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301) (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895) := by simp only [q11EdgeS005G033082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5052516445449757922521 : Int) * (116441028387382629838428444735811789264922845061874518662976227957968586531657219223551953940937499301 : Int) * (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) = (588320210852332842789725408388315868881788905361559596563528251617552083089788482815823350315745865414464833365722649657821 : Int) * 5153373582879807433086169 * 349117570254435150792354951609498764616598407257515627502932403113637247232549981019660327474203226895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH1) = N3.frac (588320210852332842789725408388315868881788905361559596563528251617552083089788482815823350315745865414464833365722649657821) (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 + (588320210852332842789725408388315868881788905361559596563528251617552083089788482815823350315745865414464833365722649657821 : Int) * 1) * (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) = (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076 : Int) * 1 * 1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH1)) = N3.frac (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076) (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076 : Int) * 1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 = (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076 : Int) * 1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F01LogY ^ 2) * q11EdgeS005G033082F01LogH1)) = q11EdgeS005G033082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 0 5 q11EdgeS005G033082F01LogH1 q11EdgeS005G033082F01LogH0 q11EdgeS005G033082F01LogH1_exact hBridge32
theorem q11EdgeS005G033082F01LogP0_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F01LogP0 := by
  have hBridge1 : q11EdgeS005G033082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082F01LogP1_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F01LogP1 := by
  have hBridge1 : q11EdgeS005G033082F01LogP1 = N3.frac (5052516445449757922521) (5153373582879807433086169) := by simp only [q11EdgeS005G033082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge10 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5052516445449757922521 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 1 * 5153373582879807433086169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogP0 * (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5052516445449757922521 : Int) * 5153373582879807433086169 = (5052516445449757922521 : Int) * 5153373582879807433086169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F01LogP0 * (q11EdgeS005G033082F01LogY ^ 2)) = q11EdgeS005G033082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 0 q11EdgeS005G033082F01LogP0 q11EdgeS005G033082F01LogP1 q11EdgeS005G033082F01LogP0_exact hBridge19
theorem q11EdgeS005G033082F01LogP2_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F01LogP2 := by
  have hBridge1 : q11EdgeS005G033082F01LogP2 = N3.frac (25527922431540256624815058904560405838995441) (26557259284723463490601053227688389742395779096561) := by simp only [q11EdgeS005G033082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F01LogP1 = N3.frac (5052516445449757922521) (5153373582879807433086169) := by simp only [q11EdgeS005G033082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge10 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge9.trans hBridge8
  have hInt11 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26557259284723463490601053227688389742395779096561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5052516445449757922521 : Int) * (5052516445449757922521 : Int) * (26557259284723463490601053227688389742395779096561 : Int) = (25527922431540256624815058904560405838995441 : Int) * 5153373582879807433086169 * 5153373582879807433086169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogP1 * (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (25527922431540256624815058904560405838995441) (26557259284723463490601053227688389742395779096561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26557259284723463490601053227688389742395779096561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26557259284723463490601053227688389742395779096561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25527922431540256624815058904560405838995441 : Int) * 26557259284723463490601053227688389742395779096561 = (25527922431540256624815058904560405838995441 : Int) * 26557259284723463490601053227688389742395779096561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F01LogP1 * (q11EdgeS005G033082F01LogY ^ 2)) = q11EdgeS005G033082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 1 q11EdgeS005G033082F01LogP1 q11EdgeS005G033082F01LogP2 q11EdgeS005G033082F01LogP1_exact hBridge19
theorem q11EdgeS005G033082F01LogP3_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F01LogP3 := by
  have hBridge1 : q11EdgeS005G033082F01LogP3 = N3.frac (128980247903522918635485060864691164226149818075426472553750226761) (136859478431583387049101352008785447019452682243262726984194894426884564809) := by simp only [q11EdgeS005G033082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F01LogP2 = N3.frac (25527922431540256624815058904560405838995441) (26557259284723463490601053227688389742395779096561) := by simp only [q11EdgeS005G033082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge10 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge9.trans hBridge8
  have hInt11 : (26557259284723463490601053227688389742395779096561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (136859478431583387049101352008785447019452682243262726984194894426884564809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25527922431540256624815058904560405838995441 : Int) * (5052516445449757922521 : Int) * (136859478431583387049101352008785447019452682243262726984194894426884564809 : Int) = (128980247903522918635485060864691164226149818075426472553750226761 : Int) * 26557259284723463490601053227688389742395779096561 * 5153373582879807433086169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogP2 * (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (128980247903522918635485060864691164226149818075426472553750226761) (136859478431583387049101352008785447019452682243262726984194894426884564809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136859478431583387049101352008785447019452682243262726984194894426884564809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (136859478431583387049101352008785447019452682243262726984194894426884564809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (128980247903522918635485060864691164226149818075426472553750226761 : Int) * 136859478431583387049101352008785447019452682243262726984194894426884564809 = (128980247903522918635485060864691164226149818075426472553750226761 : Int) * 136859478431583387049101352008785447019452682243262726984194894426884564809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F01LogP2 * (q11EdgeS005G033082F01LogY ^ 2)) = q11EdgeS005G033082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 2 q11EdgeS005G033082F01LogP2 q11EdgeS005G033082F01LogP3 q11EdgeS005G033082F01LogP2_exact hBridge19
theorem q11EdgeS005G033082F01LogP4_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F01LogP4 := by
  have hBridge1 : q11EdgeS005G033082F01LogP4 = N3.frac (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481) (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721) := by simp only [q11EdgeS005G033082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F01LogP3 = N3.frac (128980247903522918635485060864691164226149818075426472553750226761) (136859478431583387049101352008785447019452682243262726984194894426884564809) := by simp only [q11EdgeS005G033082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge10 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge9.trans hBridge8
  have hInt11 : (136859478431583387049101352008785447019452682243262726984194894426884564809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (128980247903522918635485060864691164226149818075426472553750226761 : Int) * (5052516445449757922521 : Int) * (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 : Int) = (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481 : Int) * 136859478431583387049101352008785447019452682243262726984194894426884564809 * 5153373582879807433086169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogP3 * (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481) (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481 : Int) * 705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 = (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481 : Int) * 705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F01LogP3 * (q11EdgeS005G033082F01LogY ^ 2)) = q11EdgeS005G033082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 3 q11EdgeS005G033082F01LogP3 q11EdgeS005G033082F01LogP4 q11EdgeS005G033082F01LogP3_exact hBridge19
theorem q11EdgeS005G033082F01LogP5_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F01LogP5 := by
  have hBridge1 : q11EdgeS005G033082F01LogP5 = N3.frac (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601) (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849) := by simp only [q11EdgeS005G033082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F01LogP4 = N3.frac (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481) (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721) := by simp only [q11EdgeS005G033082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge10 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge9.trans hBridge8
  have hInt11 : (705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (651674823670736208183517264093284304144452392764468479766270071909293512140560018784481 : Int) * (5052516445449757922521 : Int) * (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 : Int) = (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601 : Int) * 705288020716030607661323134564643968922421024762657833339257380027549994409191880847798641362026721 * 5153373582879807433086169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogP4 * (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601) (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601 : Int) * 3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 = (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601 : Int) * 3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F01LogP4 * (q11EdgeS005G033082F01LogY ^ 2)) = q11EdgeS005G033082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 4 q11EdgeS005G033082F01LogP4 q11EdgeS005G033082F01LogP5 q11EdgeS005G033082F01LogP4_exact hBridge19
theorem q11EdgeS005G033082F01LogP6_exact : (q11EdgeS005G033082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F01LogP6 := by
  have hBridge1 : q11EdgeS005G033082F01LogP6 = N3.frac (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121) (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481) := by simp only [q11EdgeS005G033082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F01LogP5 = N3.frac (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601) (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849) := by simp only [q11EdgeS005G033082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge10 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge9.trans hBridge8
  have hInt11 : (3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3292597763681965871957553867107958644563560627341902024160164170157502769612927776391261129080065910195196601 : Int) * (5052516445449757922521 : Int) * (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 : Int) = (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121 : Int) * 3634612654279578500517865119163885782516835052532116522535627345622837889861931835769846697011950243517870936207941673521849 * 5153373582879807433086169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F01LogP5 * (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121) (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121 : Int) * 18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 = (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121 : Int) * 18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F01LogP5 * (q11EdgeS005G033082F01LogY ^ 2)) = q11EdgeS005G033082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01LogY ^ 2) 5 q11EdgeS005G033082F01LogP5 q11EdgeS005G033082F01LogP6 q11EdgeS005G033082F01LogP5_exact hBridge19
def q11EdgeS005G033082F01LogPositive : QI := ⟨((831001280199 : Rat) / 1099511627776), ((831001280201 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F01LogPositive_exact : logPos q11EdgeS005G033082F01LogArgument q11EdgeS005G033082F01LogK = q11EdgeS005G033082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082F01LogArgument q11EdgeS005G033082F01LogK q11EdgeS005G033082F01LogDown q11EdgeS005G033082F01LogUp q11EdgeS005G033082F01LogY q11EdgeS005G033082F01LogH0 q11EdgeS005G033082F01LogP6 q11EdgeS005G033082F01LogPositive
    q11EdgeS005G033082F01LogDown_exact q11EdgeS005G033082F01LogUp_exact q11EdgeS005G033082F01LogY_exact q11EdgeS005G033082F01LogH0_exact q11EdgeS005G033082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F01LogDown = N3.frac (1170592683237) (1099511627776) := by simp only [q11EdgeS005G033082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F01LogUp = N3.frac (585296341619) (549755813888) := by simp only [q11EdgeS005G033082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F01LogY = N3.frac (71081055461) (2270104311013) := by simp only [q11EdgeS005G033082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082F01LogH0 = N3.frac (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076) (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255) := by simp only [q11EdgeS005G033082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F01LogP6 = N3.frac (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121) (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481) := by simp only [q11EdgeS005G033082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1170592683237 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2270104311013 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2270104311013 ≤ (71081055461 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71081055461 : Int) * (1799721584079243690599132959394511778214715139908759238251699064334922307564746047188889938371231116406760578256296851042973076 : Int) * (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) = (127926109732295495390411294205234352686297898426170889893865133869472419623135813628614008852390350992157895698384267141465224909485768036 : Int) * 2270104311013 * 1799133263868391357756343233986123462345833351003397678655135536083304755481656258706074115020915370541346113422931128393315255 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0) = N3.frac (127926109732295495390411294205234352686297898426170889893865133869472419623135813628614008852390350992157895698384267141465224909485768036) (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (127926109732295495390411294205234352686297898426170889893865133869472419623135813628614008852390350992157895698384267141465224909485768036 : Int) * (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) = (255852219464590990780822588410468705372595796852341779787730267738944839246271627257228017704780701984315791396768534282930449818971536072 : Int) * 1 * 4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) = N3.frac (255852219464590990780822588410468705372595796852341779787730267738944839246271627257228017704780701984315791396768534282930449818971536072) (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42520227018187872632561285358713634414476541638298477991084900809697235927332826365530325336825803274225355510246868131896425354315922594118478432910440415275253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71081055461 : Int) * (16635904349254228247885196729861157360800725111803566693139942108379561170538702265836543692980450368819395250203748021858920551121 : Int) * (42520227018187872632561285358713634414476541638298477991084900809697235927332826365530325336825803274225355510246868131896425354315922594118478432910440415275253 : Int) = (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * 2270104311013 * 18730516836565038316288162786807680001030596606045157294627204364120113012110510412740627891552501928901527461647619537468472875090202164169321206481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) = N3.frac (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781) (42520227018187872632561285358713634414476541638298477991084900809697235927332826365530325336825803274225355510246868131896425354315922594118478432910440415275253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2270104311013 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (71081055461 : Int) * (71081055461 : Int) * (5153373582879807433086169 : Int) = (5052516445449757922521 : Int) * 2270104311013 * 2270104311013 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) = N3.frac (5052516445449757922521) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082F01LogY ^ 2) = (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogY) := pow_two q11EdgeS005G033082F01LogY
  have hBridge38 : (q11EdgeS005G033082F01LogY ^ 2) = N3.frac (5052516445449757922521) (5153373582879807433086169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5153373582879807433086169 - (5052516445449757922521 : Int) * 1) * (5153373582879807433086169 : Int) = (5148321066434357675163648 : Int) * 1 * 5153373582879807433086169 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2)) = N3.frac (5148321066434357675163648) (5153373582879807433086169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (42520227018187872632561285358713634414476541638298477991084900809697235927332826365530325336825803274225355510246868131896425354315922594118478432910440415275253 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5153373582879807433086169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (42478538958353173482929386320653615210110693032751171230325177845707428130096738872141971877413096462862086062012771633623287736253482942842972186382947871358976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5148321066434357675163648 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * 5153373582879807433086169 * (42478538958353173482929386320653615210110693032751171230325177845707428130096738872141971877413096462862086062012771633623287736253482942842972186382947871358976 : Int) = (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * 42520227018187872632561285358713634414476541638298477991084900809697235927332826365530325336825803274225355510246868131896425354315922594118478432910440415275253 * (5148321066434357675163648 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))) = N3.frac (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781) (42478538958353173482929386320653615210110693032751171230325177845707428130096738872141971877413096462862086062012771633623287736253482942842972186382947871358976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42478538958353173482929386320653615210110693032751171230325177845707428130096738872141971877413096462862086062012771633623287736253482942842972186382947871358976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * (21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 : Int) = (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * 1 * 42478538958353173482929386320653615210110693032751171230325177845707428130096738872141971877413096462862086062012771633623287736253482942842972186382947871358976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2)))) = N3.frac (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781) (21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G033082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G033082F01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G033082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((585296341619 : Int) * 1099511627776 - (1170592683237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082F01LogUp - q11EdgeS005G033082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1170592683237 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1170592683237 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1170592683237 : Int) = (1 : Int) * 1099511627776 * (1170592683237 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082F01LogUp - q11EdgeS005G033082F01LogDown) / q11EdgeS005G033082F01LogDown) = N3.frac (1) (1170592683237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((255852219464590990780822588410468705372595796852341779787730267738944839246271627257228017704780701984315791396768534282930449818971536072 : Int) * 21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 - (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * 4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315) * (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 : Int) = (24392766136361859499484208315155755711042996074871658971568098420606832265746595989667271370443499363958785790023926624920509022725304189580692592808914160750879 : Int) * 4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 * 21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) = N3.frac (24392766136361859499484208315155755711042996074871658971568098420606832265746595989667271370443499363958785790023926624920509022725304189580692592808914160750879) (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((24392766136361859499484208315155755711042996074871658971568098420606832265746595989667271370443499363958785790023926624920509022725304189580692592808914160750879 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280) * (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 : Int) = (28066157818619848293252458377495237198635875900576139831013265312644159783709813138121254255980523134630214776637070725229931335072070892638339197301368437865946590236981440751 : Int) * 389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogK : Rat) * L2.lo)) = N3.frac (28066157818619848293252458377495237198635875900576139831013265312644159783709813138121254255980523134630214776637070725229931335072070892638339197301368437865946590236981440751) (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1168159821354712270780558123817974418278044058400657208833942390756954273577660318983904226628860152728707366705351219924640412746970780928181735125531066462371840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((255852219464590990780822588410468705372595796852341779787730267738944839246271627257228017704780701984315791396768534282930449818971536072 : Int) * 21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 + (1182497639693230912076680524716156761192724729041124749852692593240056860401903575004893727801293149054809338872212584691822972011824486721781 : Int) * 4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315) * (1168159821354712270780558123817974418278044058400657208833942390756954273577660318983904226628860152728707366705351219924640412746970780928181735125531066462371840 : Int) = (73178298409085578628527365311722667461563845943392220645904015456344219281035973225408068755539891342414667428214026270790554344119296884842604699727436021648547 : Int) * 4084220178394524490308107150718413048091342068010885079525460032574522942514791716130051661757668801327344115641528420296257568626677403315 * 21239269479176586741464693160326807605055346516375585615162588922853714065048369436070985938706548231431043031006385816811643868126741471421486093191473935679488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) = N3.frac (73178298409085578628527365311722667461563845943392220645904015456344219281035973225408068755539891342414667428214026270790554344119296884842604699727436021648547) (1168159821354712270780558123817974418278044058400657208833942390756954273577660318983904226628860152728707366705351219924640412746970780928181735125531066462371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1168159821354712270780558123817974418278044058400657208833942390756954273577660318983904226628860152728707366705351219924640412746970780928181735125531066462371840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1170592683237 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((73178298409085578628527365311722667461563845943392220645904015456344219281035973225408068755539891342414667428214026270790554344119296884842604699727436021648547 : Int) * 1170592683237 + (1 : Int) * 1168159821354712270780558123817974418278044058400657208833942390756954273577660318983904226628860152728707366705351219924640412746970780928181735125531066462371840) * (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 : Int) = (24392766136694500104067799454178975348599491440265734977311047696727740484052823942139807801088093678429344564441602747893733825514173334609881425877835155992289 : Int) * 1168159821354712270780558123817974418278044058400657208833942390756954273577660318983904226628860152728707366705351219924640412746970780928181735125531066462371840 * 1170592683237 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogUp - q11EdgeS005G033082F01LogDown) / q11EdgeS005G033082F01LogDown)) = N3.frac (24392766136694500104067799454178975348599491440265734977311047696727740484052823942139807801088093678429344564441602747893733825514173334609881425877835155992289) (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((24392766136694500104067799454178975348599491440265734977311047696727740484052823942139807801088093678429344564441602747893733825514173334609881425877835155992289 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280) * (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 : Int) = (28066157818651571373408114977125731989776433641741307399077220361738149533101770301873955174989141911027779364226394675731957631531013263212406850701590382250598147368606650129 : Int) * 389386607118237423593519374605991472759348019466885736277980796918984757859220106327968075542953384242902455568450406641546804248990260309393911708510355487457280 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogUp - q11EdgeS005G033082F01LogDown) / q11EdgeS005G033082F01LogDown)) + ((q11EdgeS005G033082F01LogK : Rat) * L2.hi)) = N3.frac (28066157818651571373408114977125731989776433641741307399077220361738149533101770301873955174989141911027779364226394675731957631531013263212406850701590382250598147368606650129) (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (831001280199 : Int) * 37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 ≤ (28066157818619848293252458377495237198635875900576139831013265312644159783709813138121254255980523134630214776637070725229931335072070892638339197301368437865946590236981440751 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (28066157818619848293252458377495237198635875900576139831013265312644159783709813138121254255980523134630214776637070725229931335072070892638339197301368437865946590236981440751 : Int) * 1099511627776 < ((831001280199 : Int)+1) * 37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogK : Rat) * L2.lo))) = N3.frac (831001280199) 1099511627776 := root129_rdn_cert (831001280199 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((831001280201 : Int)-1) * 37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 < (28066157818651571373408114977125731989776433641741307399077220361738149533101770301873955174989141911027779364226394675731957631531013263212406850701590382250598147368606650129 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (28066157818651571373408114977125731989776433641741307399077220361738149533101770301873955174989141911027779364226394675731957631531013263212406850701590382250598147368606650129 : Int) * 1099511627776 ≤ (831001280201 : Int) * 37134800636123411521293580494498393321928789087952207210348205272577739511415491707608039430899942802705998951764145530848198342227006941737548037386928128000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogUp - q11EdgeS005G033082F01LogDown) / q11EdgeS005G033082F01LogDown)) + ((q11EdgeS005G033082F01LogK : Rat) * L2.hi))) = N3.frac (831001280201) 1099511627776 := root129_rup_cert (831001280201 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082F01LogPositive.lo = N3.frac (831001280199) (1099511627776) := by simp only [q11EdgeS005G033082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082F01LogPositive.hi = N3.frac (831001280201) (1099511627776) := by simp only [q11EdgeS005G033082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (831001280199 : Int) * 1099511627776 = (831001280199 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogK : Rat) * L2.lo))) = q11EdgeS005G033082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (831001280201 : Int) * 1099511627776 = (831001280201 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F01LogY * q11EdgeS005G033082F01LogP6) / ((1 : Rat) - (q11EdgeS005G033082F01LogY ^ 2))))) + ((q11EdgeS005G033082F01LogUp - q11EdgeS005G033082F01LogDown) / q11EdgeS005G033082F01LogDown)) + ((q11EdgeS005G033082F01LogK : Rat) * L2.hi))) = q11EdgeS005G033082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082F01LogValue : QI := ⟨((831001280199 : Rat) / 1099511627776), ((831001280201 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F01LogValue_exact : logI q11EdgeS005G033082F01LogArgument = q11EdgeS005G033082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082F01LogArgument q11EdgeS005G033082F01LogK q11EdgeS005G033082F01LogPositive q11EdgeS005G033082F01LogValue q11EdgeS005G033082F01LogK_exact q11EdgeS005G033082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F01LogArgument = N3.frac (83586868171606368654329646639243849157544599481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (83586868171606368654329646639243849157544599481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F01LogPositive.lo = N3.frac (831001280199) (1099511627776) := by simp only [q11EdgeS005G033082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082F01LogPositive.hi = N3.frac (831001280201) (1099511627776) := by simp only [q11EdgeS005G033082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082F01LogValue.lo = N3.frac (831001280199) (1099511627776) := by simp only [q11EdgeS005G033082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082F01LogValue.hi = N3.frac (831001280201) (1099511627776) := by simp only [q11EdgeS005G033082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (831001280199 : Int) * 1099511627776 = (831001280199 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F01LogPositive.lo = q11EdgeS005G033082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (831001280201 : Int) * 1099511627776 = (831001280201 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082F01LogPositive.hi = q11EdgeS005G033082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082F01AtanMagnitude : Rat := ((280219366634343272428309 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082F01AtanReduced : Rat := ((71161609977950000000000 : Rat) / 280219366634343272428309)
def q11EdgeS005G033082F01AtanRatio : Rat := ((4427073277456727571691 : Rat) / 1192039076515323089713236)
def q11EdgeS005G033082F01AtanDown : Rat := ((1020859685 : Rat) / 274877906944)
def q11EdgeS005G033082F01AtanUp : Rat := ((4083438741 : Rat) / 1099511627776)
def q11EdgeS005G033082F01AtanIndex : Nat := 1
theorem q11EdgeS005G033082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082F01AtanArgument = q11EdgeS005G033082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082F01AtanArgument = N3.frac (280219366634343272428309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 71161609977950000000000 ≤ (280219366634343272428309 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G033082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082F01AtanMagnitude = N3.frac (280219366634343272428309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (280219366634343272428309 : Int) * 71161609977950000000000 = (280219366634343272428309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082F01AtanArgument = q11EdgeS005G033082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082F01AtanMagnitude = q11EdgeS005G033082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G033082F01AtanMagnitude = N3.frac (280219366634343272428309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (280219366634343272428309 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (280219366634343272428309 : Int) = (71161609977950000000000 : Int) * 1 * (280219366634343272428309 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082F01AtanMagnitude) = N3.frac (71161609977950000000000) (280219366634343272428309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082F01AtanReduced = N3.frac (71161609977950000000000) (280219366634343272428309) := by simp only [q11EdgeS005G033082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 280219366634343272428309 = (71161609977950000000000 : Int) * 280219366634343272428309 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082F01AtanMagnitude) = q11EdgeS005G033082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082F01AtanIndex_exact : atIdx q11EdgeS005G033082F01AtanReduced = q11EdgeS005G033082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G033082F01AtanReduced = N3.frac (71161609977950000000000) (280219366634343272428309) := by simp only [q11EdgeS005G033082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (280219366634343272428309 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 280219366634343272428309 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (280219366634343272428309 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (71161609977950000000000 : Int) * 8 < (3 : Int) * 280219366634343272428309 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082F01AtanIndex]
theorem q11EdgeS005G033082F01AtanRatio_exact : (q11EdgeS005G033082F01AtanReduced - (q11EdgeS005G033082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082F01AtanReduced * ((q11EdgeS005G033082F01AtanIndex : Rat) / 4)) = q11EdgeS005G033082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G033082F01AtanReduced = N3.frac (71161609977950000000000) (280219366634343272428309) := by simp only [q11EdgeS005G033082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1120877466537373089713236 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 4 - (1 : Int) * 280219366634343272428309) * (1120877466537373089713236 : Int) = (4427073277456727571691 : Int) * 280219366634343272428309 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082F01AtanReduced - ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4427073277456727571691) (1120877466537373089713236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (280219366634343272428309 : Int) = (17790402494487500000000 : Int) * 280219366634343272428309 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F01AtanReduced * ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (17790402494487500000000) (280219366634343272428309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 280219366634343272428309 + (17790402494487500000000 : Int) * 1) * (280219366634343272428309 : Int) = (298009769128830772428309 : Int) * 1 * 280219366634343272428309 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082F01AtanReduced * ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (298009769128830772428309) (280219366634343272428309) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1120877466537373089713236 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (280219366634343272428309 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1192039076515323089713236 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (298009769128830772428309 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4427073277456727571691 : Int) * 280219366634343272428309 * (1192039076515323089713236 : Int) = (4427073277456727571691 : Int) * 1120877466537373089713236 * (298009769128830772428309 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082F01AtanReduced - ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F01AtanReduced * ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4427073277456727571691) (1192039076515323089713236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082F01AtanRatio = N3.frac (4427073277456727571691) (1192039076515323089713236) := by simp only [q11EdgeS005G033082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1192039076515323089713236 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1192039076515323089713236 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4427073277456727571691 : Int) * 1192039076515323089713236 = (4427073277456727571691 : Int) * 1192039076515323089713236 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082F01AtanReduced - ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F01AtanReduced * ((q11EdgeS005G033082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082F01AtanDown_exact : rdn q11EdgeS005G033082F01AtanRatio = q11EdgeS005G033082F01AtanDown := by
  have hBridge1 : q11EdgeS005G033082F01AtanRatio = N3.frac (4427073277456727571691) (1192039076515323089713236) := by simp only [q11EdgeS005G033082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1192039076515323089713236 : Nat) := by decide +kernel
  have hInt3 : (4083438740 : Int) * 1192039076515323089713236 ≤ (4427073277456727571691 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4427073277456727571691 : Int) * 1099511627776 < ((4083438740 : Int)+1) * 1192039076515323089713236 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082F01AtanRatio) = N3.frac (4083438740) 1099511627776 := root129_rdn_cert (4083438740 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4083438740 : Int) * 274877906944 = (1020859685 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082F01AtanRatio) = q11EdgeS005G033082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082F01AtanUp_exact : rup q11EdgeS005G033082F01AtanRatio = q11EdgeS005G033082F01AtanUp := by
  have hBridge1 : q11EdgeS005G033082F01AtanRatio = N3.frac (4427073277456727571691) (1192039076515323089713236) := by simp only [q11EdgeS005G033082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1192039076515323089713236 : Nat) := by decide +kernel
  have hInt3 : ((4083438741 : Int)-1) * 1192039076515323089713236 < (4427073277456727571691 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4427073277456727571691 : Int) * 1099511627776 ≤ (4083438741 : Int) * 1192039076515323089713236 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082F01AtanRatio) = N3.frac (4083438741) 1099511627776 := root129_rup_cert (4083438741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F01AtanUp = N3.frac (4083438741) (1099511627776) := by simp only [q11EdgeS005G033082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4083438741 : Int) * 1099511627776 = (4083438741 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082F01AtanRatio) = q11EdgeS005G033082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082F01AtanH0 : Rat := ((1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G033082F01AtanH1 : Rat := ((7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G033082F01AtanH2 : Rat := ((298928943600010921234345639081065995023349817639580562718921952257513133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G033082F01AtanH3 : Rat := ((565184023171491825184203797704693781830429843279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G033082F01AtanH4 : Rat := ((831127121594589432917471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G033082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F01AtanP1 : Rat := ((1042154496458299225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G033082F01AtanP2 : Rat := ((1086085994488251211904169379635600625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G033082F01AtanP3 : Rat := ((1131869402696314589220698642153763633959886548847015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G033082F01AtanP4 : Rat := ((1179582787423533641843678112777679436110216254807840636200511904500390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G033082F01AtanP5 : Rat := ((1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G033082F01AtanP6 : Rat := ((1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G033082F01AtanH6_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 6 0 = q11EdgeS005G033082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082F01AtanH5_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 5 1 = q11EdgeS005G033082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1042154496458299225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH6)) = q11EdgeS005G033082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F01AtanDown ^ 2) 5 0 q11EdgeS005G033082F01AtanH6 q11EdgeS005G033082F01AtanH5 q11EdgeS005G033082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9c643eb586a73884 : q11EdgeS005G033082F01AtanH4 = N3.frac (831127121594589432917471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanH4_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 4 2 = q11EdgeS005G033082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH4 = N3.frac (831127121594589432917471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c643eb586a73884
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1042154496458299225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1042154496458299225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH5) = N3.frac (-1042154496458299225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1042154496458299225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831127121594589432917471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH5)) = N3.frac (831127121594589432917471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831127121594589432917471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831127121594589432917471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH5)) = q11EdgeS005G033082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F01AtanDown ^ 2) 4 1 q11EdgeS005G033082F01AtanH5 q11EdgeS005G033082F01AtanH4 q11EdgeS005G033082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_565c35e29d29f78f : q11EdgeS005G033082F01AtanH3 = N3.frac (565184023171491825184203797704693781830429843279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanH3_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 3 3 = q11EdgeS005G033082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH3 = N3.frac (565184023171491825184203797704693781830429843279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_565c35e29d29f78f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F01AtanH4 = N3.frac (831127121594589432917471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c643eb586a73884
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1042154496458299225 : Int) * (831127121594589432917471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-866162866898244982492313900898882448259975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH4) = N3.frac (-866162866898244982492313900898882448259975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-866162866898244982492313900898882448259975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565184023171491825184203797704693781830429843279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH4)) = N3.frac (565184023171491825184203797704693781830429843279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565184023171491825184203797704693781830429843279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565184023171491825184203797704693781830429843279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH4)) = q11EdgeS005G033082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F01AtanDown ^ 2) 3 2 q11EdgeS005G033082F01AtanH4 q11EdgeS005G033082F01AtanH3 q11EdgeS005G033082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a7600343f4120ea : q11EdgeS005G033082F01AtanH2 = N3.frac (298928943600010921234345639081065995023349817639580562718921952257513133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanH2_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 2 4 = q11EdgeS005G033082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH2 = N3.frac (298928943600010921234345639081065995023349817639580562718921952257513133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a7600343f4120ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F01AtanH3 = N3.frac (565184023171491825184203797704693781830429843279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_565c35e29d29f78f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1042154496458299225 : Int) * (565184023171491825184203797704693781830429843279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-589009071074561784444840761533977187767943509860990310975637158775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH3) = N3.frac (-589009071074561784444840761533977187767943509860990310975637158775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-589009071074561784444840761533977187767943509860990310975637158775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298928943600010921234345639081065995023349817639580562718921952257513133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH3)) = N3.frac (298928943600010921234345639081065995023349817639580562718921952257513133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298928943600010921234345639081065995023349817639580562718921952257513133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298928943600010921234345639081065995023349817639580562718921952257513133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH3)) = q11EdgeS005G033082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F01AtanDown ^ 2) 2 3 q11EdgeS005G033082F01AtanH3 q11EdgeS005G033082F01AtanH2 q11EdgeS005G033082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b437b16daf3cd377 : q11EdgeS005G033082F01AtanH1 = N3.frac (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanH1_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 1 5 = q11EdgeS005G033082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH1 = N3.frac (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b437b16daf3cd377
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F01AtanH2 = N3.frac (298928943600010921234345639081065995023349817639580562718921952257513133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a7600343f4120ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1042154496458299225 : Int) * (298928943600010921234345639081065995023349817639580562718921952257513133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-62306028538856142079085778515912576991855979025384813863969119607482096978020247456244385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH2) = N3.frac (-62306028538856142079085778515912576991855979025384813863969119607482096978020247456244385) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-62306028538856142079085778515912576991855979025384813863969119607482096978020247456244385 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH2)) = N3.frac (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH2)) = q11EdgeS005G033082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F01AtanDown ^ 2) 1 4 q11EdgeS005G033082F01AtanH2 q11EdgeS005G033082F01AtanH1 q11EdgeS005G033082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2665ef540034fdf9 : q11EdgeS005G033082F01AtanH0 = N3.frac (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanH0_exact : hsum (-q11EdgeS005G033082F01AtanDown ^ 2) 0 6 = q11EdgeS005G033082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge8 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (-1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F01AtanH0 = N3.frac (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2665ef540034fdf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F01AtanH1 = N3.frac (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b437b16daf3cd377
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1042154496458299225 : Int) * (7528822662503721718706096178582545770669235327010274997537311131694185801828314445806380457311 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-7846196390765397797270297658416890863448570850150526608591328322054170430674061209782787832642563383896776883975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH1) = N3.frac (-7846196390765397797270297658416890863448570850150526608591328322054170430674061209782787832642563383896776883975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-7846196390765397797270297658416890863448570850150526608591328322054170430674061209782787832642563383896776883975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH1)) = N3.frac (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F01AtanDown ^ 2)) * q11EdgeS005G033082F01AtanH1)) = q11EdgeS005G033082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F01AtanDown ^ 2) 0 5 q11EdgeS005G033082F01AtanH1 q11EdgeS005G033082F01AtanH0 q11EdgeS005G033082F01AtanH1_exact hBridge33
theorem q11EdgeS005G033082F01AtanP0_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c2dbfb60d219222 : q11EdgeS005G033082F01AtanP1 = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanP1_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP1 = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7c2dbfb60d219222
  have hBridge2 : q11EdgeS005G033082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge10 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1042154496458299225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F01AtanP0 * (q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1042154496458299225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1042154496458299225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F01AtanP0 * (q11EdgeS005G033082F01AtanDown ^ 2)) = q11EdgeS005G033082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01AtanDown ^ 2) 0 q11EdgeS005G033082F01AtanP0 q11EdgeS005G033082F01AtanP1 q11EdgeS005G033082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3d6027ea5092381 : q11EdgeS005G033082F01AtanP2 = N3.frac (1086085994488251211904169379635600625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanP2_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP2 = N3.frac (1086085994488251211904169379635600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f3d6027ea5092381
  have hBridge2 : q11EdgeS005G033082F01AtanP1 = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7c2dbfb60d219222
  have hBridge3 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge10 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1042154496458299225 : Int) * (1042154496458299225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1086085994488251211904169379635600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F01AtanP1 * (q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (1086085994488251211904169379635600625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1086085994488251211904169379635600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1086085994488251211904169379635600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F01AtanP1 * (q11EdgeS005G033082F01AtanDown ^ 2)) = q11EdgeS005G033082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01AtanDown ^ 2) 1 q11EdgeS005G033082F01AtanP1 q11EdgeS005G033082F01AtanP2 q11EdgeS005G033082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4600193198536871 : q11EdgeS005G033082F01AtanP3 = N3.frac (1131869402696314589220698642153763633959886548847015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanP3_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP3 = N3.frac (1131869402696314589220698642153763633959886548847015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4600193198536871
  have hBridge2 : q11EdgeS005G033082F01AtanP2 = N3.frac (1086085994488251211904169379635600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f3d6027ea5092381
  have hBridge3 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge10 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1086085994488251211904169379635600625 : Int) * (1042154496458299225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1131869402696314589220698642153763633959886548847015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F01AtanP2 * (q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (1131869402696314589220698642153763633959886548847015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1131869402696314589220698642153763633959886548847015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1131869402696314589220698642153763633959886548847015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F01AtanP2 * (q11EdgeS005G033082F01AtanDown ^ 2)) = q11EdgeS005G033082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01AtanDown ^ 2) 2 q11EdgeS005G033082F01AtanP2 q11EdgeS005G033082F01AtanP3 q11EdgeS005G033082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_287ffe7710b89621 : q11EdgeS005G033082F01AtanP4 = N3.frac (1179582787423533641843678112777679436110216254807840636200511904500390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanP4_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP4 = N3.frac (1179582787423533641843678112777679436110216254807840636200511904500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_287ffe7710b89621
  have hBridge2 : q11EdgeS005G033082F01AtanP3 = N3.frac (1131869402696314589220698642153763633959886548847015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4600193198536871
  have hBridge3 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge10 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1131869402696314589220698642153763633959886548847015625 : Int) * (1042154496458299225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1179582787423533641843678112777679436110216254807840636200511904500390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F01AtanP3 * (q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (1179582787423533641843678112777679436110216254807840636200511904500390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1179582787423533641843678112777679436110216254807840636200511904500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1179582787423533641843678112777679436110216254807840636200511904500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F01AtanP3 * (q11EdgeS005G033082F01AtanDown ^ 2)) = q11EdgeS005G033082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01AtanDown ^ 2) 3 q11EdgeS005G033082F01AtanP3 q11EdgeS005G033082F01AtanP4 q11EdgeS005G033082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_829d996ebf267d18 : q11EdgeS005G033082F01AtanP5 = N3.frac (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanP5_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP5 = N3.frac (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_829d996ebf267d18
  have hBridge2 : q11EdgeS005G033082F01AtanP4 = N3.frac (1179582787423533641843678112777679436110216254807840636200511904500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_287ffe7710b89621
  have hBridge3 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge10 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1179582787423533641843678112777679436110216254807840636200511904500390625 : Int) * (1042154496458299225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F01AtanP4 * (q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F01AtanP4 * (q11EdgeS005G033082F01AtanDown ^ 2)) = q11EdgeS005G033082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01AtanDown ^ 2) 4 q11EdgeS005G033082F01AtanP4 q11EdgeS005G033082F01AtanP5 q11EdgeS005G033082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c26816095192a949 : q11EdgeS005G033082F01AtanP6 = N3.frac (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanP6_exact : (q11EdgeS005G033082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G033082F01AtanP6 = N3.frac (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c26816095192a949
  have hBridge2 : q11EdgeS005G033082F01AtanP5 = N3.frac (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_829d996ebf267d18
  have hBridge3 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1020859685 : Int) * (1020859685 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1042154496458299225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F01AtanDown ^ 2) = (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanDown) := pow_two q11EdgeS005G033082F01AtanDown
  have hBridge10 : (q11EdgeS005G033082F01AtanDown ^ 2) = N3.frac (1042154496458299225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1229307505858249718354188089226438923024479704348021859228699726270806274035803035634765625 : Int) * (1042154496458299225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F01AtanP5 * (q11EdgeS005G033082F01AtanDown ^ 2)) = N3.frac (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F01AtanP5 * (q11EdgeS005G033082F01AtanDown ^ 2)) = q11EdgeS005G033082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F01AtanDown ^ 2) 5 q11EdgeS005G033082F01AtanP5 q11EdgeS005G033082F01AtanP6 q11EdgeS005G033082F01AtanP5_exact hBridge19
def q11EdgeS005G033082F01AtanSeries : QI := ⟨((1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815 : Rat) / (9009 * 2 ^ 494)), ((1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G033082F01AtanShifted : QI := ⟨((54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G033082F01AtanPositive : QI := ⟨((290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G033082F01AtanValue : QI := ⟨((726834258773 : Rat) / 549755813888), ((363417129387 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_55a04569719624ec : q11EdgeS005G033082F01AtanSeries.lo = N3.frac (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66ad579fb8985b9d : q11EdgeS005G033082F01AtanSeries.hi = N3.frac (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanSeries_exact : atser q11EdgeS005G033082F01AtanRatio = q11EdgeS005G033082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082F01AtanRatio q11EdgeS005G033082F01AtanDown q11EdgeS005G033082F01AtanUp q11EdgeS005G033082F01AtanH0 q11EdgeS005G033082F01AtanP6 q11EdgeS005G033082F01AtanSeries
    q11EdgeS005G033082F01AtanDown_exact q11EdgeS005G033082F01AtanUp_exact q11EdgeS005G033082F01AtanH0_exact q11EdgeS005G033082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F01AtanDown = N3.frac (1020859685) (274877906944) := by simp only [q11EdgeS005G033082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F01AtanUp = N3.frac (4083438741) (1099511627776) := by simp only [q11EdgeS005G033082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F01AtanH0 = N3.frac (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2665ef540034fdf9
  have hBridge7 : q11EdgeS005G033082F01AtanP6 = N3.frac (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c26816095192a949
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (1020859685 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1020859685 : Int) * (1706591547184945115484038654039811856041652758581184508278901866743070770057542260545670624376870266129053178053279993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (1742190509282885707335324322890906308817946982004569064048479651829243202253650023974841241715125101166371396695720326870782205 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanH0) = N3.frac (1742190509282885707335324322890906308817946982004569064048479651829243202253650023974841241715125101166371396695720326870782205) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1020859685 : Int) * (1281128344760111959895069643395175162496067249878995433832396060334662254339042854072965363484060468994140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) = N3.frac (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) / (13 : Rat)) = N3.frac (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((1742190509282885707335324322890906308817946982004569064048479651829243202253650023974841241715125101166371396695720326870782205 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanH0) - ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) / (13 : Rat))) = N3.frac (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((1742190509282885707335324322890906308817946982004569064048479651829243202253650023974841241715125101166371396695720326870782205 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1307852278476379295943213429209460846905559026450287566698578184948484303545945171210428387982248472898310665283203125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1711270510104708167326744308576537316050805789426183342684780914657043560166660241682770557810980867096460052279197189363387342760281524993388268339065 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanH0) + ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) / (13 : Rat))) = N3.frac (1711270510104708167326744308576537316050805789426183342684780914657043560166660241682770557810980867096460052279197189363387342760281524993388268339065) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((4083438741 : Int) * 274877906944 - (1020859685 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082F01AtanUp - q11EdgeS005G033082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1711270510104708167326744308576537316050805789426183342684780914657043560166660241682770557810980867096460052279197189363387342760281524993388268339065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanH0) + ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F01AtanUp - q11EdgeS005G033082F01AtanDown)) = N3.frac (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082F01AtanSeries.lo = N3.frac (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55a04569719624ec
  have hBridge52 : q11EdgeS005G033082F01AtanSeries.hi = N3.frac (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66ad579fb8985b9d
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanH0) - ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) / (13 : Rat))) = q11EdgeS005G033082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanH0) + ((q11EdgeS005G033082F01AtanDown * q11EdgeS005G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F01AtanUp - q11EdgeS005G033082F01AtanDown)) = q11EdgeS005G033082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3604289727eee55f : q11EdgeS005G033082F01AtanShifted.lo = N3.frac (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6182f48189a14e8c : q11EdgeS005G033082F01AtanShifted.hi = N3.frac (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanShifted_exact : atanS q11EdgeS005G033082F01AtanReduced = q11EdgeS005G033082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082F01AtanReduced q11EdgeS005G033082F01AtanRatio q11EdgeS005G033082F01AtanIndex q11EdgeS005G033082F01AtanSeries q11EdgeS005G033082F01AtanShifted
    q11EdgeS005G033082F01AtanIndex_exact q11EdgeS005G033082F01AtanRatio_exact q11EdgeS005G033082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F01AtanSeries.lo = N3.frac (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55a04569719624ec
  have hBridge9 : q11EdgeS005G033082F01AtanSeries.hi = N3.frac (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66ad579fb8985b9d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (1711270510104708167326744308574724632792837527722006048871896601923232455356000143115326328446642267851745372271899535617643946376844466411305748807815 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082F01AtanSeries.lo) = N3.frac (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (1711270510523785931626208147101904239907639891825668463864432012581904053249436519866041078850702798352798993855959401021041870568487171462008392236921 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082F01AtanSeries.hi) = N3.frac (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082F01AtanShifted.lo = N3.frac (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3604289727eee55f
  have hBridge21 : q11EdgeS005G033082F01AtanShifted.hi = N3.frac (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6182f48189a14e8c
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082F01AtanSeries.lo) = q11EdgeS005G033082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082F01AtanSeries.hi) = q11EdgeS005G033082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d56dbef283747401 : q11EdgeS005G033082F01AtanPositive.lo = N3.frac (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a6cc3a18c0d8ac5 : q11EdgeS005G033082F01AtanPositive.hi = N3.frac (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F01AtanPositive_exact : atanP q11EdgeS005G033082F01AtanMagnitude = q11EdgeS005G033082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082F01AtanMagnitude q11EdgeS005G033082F01AtanReduced q11EdgeS005G033082F01AtanShifted q11EdgeS005G033082F01AtanPositive
    q11EdgeS005G033082F01AtanReduced_exact q11EdgeS005G033082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F01AtanMagnitude = N3.frac (280219366634343272428309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (280219366634343272428309 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082F01AtanShifted.lo = N3.frac (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3604289727eee55f
  have hBridge24 : q11EdgeS005G033082F01AtanShifted.hi = N3.frac (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6182f48189a14e8c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (54642082791764454916406482252560099725221746160809214949932812270960721690032117525218597530839413943995418671977341933443637660702441748082032496615136323497007905997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F01AtanShifted.hi) = N3.frac (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (54642082791564623065772371998221625309463158716533045440610156156056445232289591351758099952088272365425751688008517990235761697976597435751778733804410254493404496691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F01AtanShifted.lo) = N3.frac (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082F01AtanPositive.lo = N3.frac (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d56dbef283747401
  have hBridge46 : q11EdgeS005G033082F01AtanPositive.hi = N3.frac (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a6cc3a18c0d8ac5
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F01AtanShifted.hi) = q11EdgeS005G033082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F01AtanShifted.lo) = q11EdgeS005G033082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082F01AtanValue_exact : atanI q11EdgeS005G033082F01AtanArgument = q11EdgeS005G033082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082F01AtanArgument q11EdgeS005G033082F01AtanMagnitude q11EdgeS005G033082F01AtanPositive q11EdgeS005G033082F01AtanValue
    q11EdgeS005G033082F01AtanMagnitude_exact q11EdgeS005G033082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F01AtanArgument = N3.frac (280219366634343272428309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71161609977950000000000 ≤ (280219366634343272428309 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G033082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F01AtanPositive.lo = N3.frac (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d56dbef283747401
  have hBridge10 : q11EdgeS005G033082F01AtanPositive.hi = N3.frac (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a6cc3a18c0d8ac5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1453668517546 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148120562826594816206565877575551524185969745654432771786663202352021317393381445945362001574306812119401579175234324059177798744976188877787435310517645503177601056768 rfl
  have hInt13 : (290489269431102809383775512004791633377121229186410588351875162405419095351494641929517604645074148703804383541897908501584277808999624664591914300913949314780000027443 : Int) * 1099511627776 < ((1453668517546 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71596880062442480766221696199500313692851509558604143042166055845361291942769088989511730320216618881995927250334053016330723230763718640371691217482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G033082F01AtanPositive.lo) = N3.frac (1453668517546) 1099511627776 := root129_rdn_cert (1453668517546 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1453668517548 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148120564517667999179456247436378665102039999347464755829283766029754589801960856127388543091232980001666513183115596007885986964839631101327008391581535917718963748863 rfl
  have hInt17 : (290489269431302641235508209473575294277743754499562017050591924796388556383381314393965015270506042957048419185339349599799141303853310862299710673603374921374399069389 : Int) * 1099511627776 ≤ (1453668517548 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71596878371369297793331326338673172776781255865572158999545492167628019534189678807485188803290450999730993242452781067622535010900276416832118136418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G033082F01AtanPositive.hi) = N3.frac (1453668517548) 1099511627776 := root129_rup_cert (1453668517548 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G033082F01AtanValue.lo = N3.frac (726834258773) (549755813888) := by simp only [q11EdgeS005G033082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G033082F01AtanValue.hi = N3.frac (363417129387) (274877906944) := by simp only [q11EdgeS005G033082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1453668517546 : Int) * 549755813888 = (726834258773 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G033082F01AtanPositive.lo) = q11EdgeS005G033082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1453668517548 : Int) * 274877906944 = (363417129387 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G033082F01AtanPositive.hi) = q11EdgeS005G033082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G033082F01 : EV := ⟨⟨((-27831338999 : Rat) / 68719476736), ((-445301423981 : Rat) / 1099511627776)⟩, ⟨((831001280199 : Rat) / 2199023255552), ((831001280201 : Rat) / 2199023255552)⟩, ⟨((726834258773 : Rat) / 549755813888), ((363417129387 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G033082F01AtU_exact : edge q11EdgeS005G033082F01U q11EdgeS005G033082Y = q11EdgeS005G033082F01 := by
  refine q11Edge082_exact q11EdgeS005G033082F01U q11EdgeS005G033082Y q11EdgeS005G033082F01LogArgument q11EdgeS005G033082F01AtanArgument q11EdgeS005G033082F01LogValue q11EdgeS005G033082F01AtanValue q11EdgeS005G033082F01
    q11EdgeS005G033082F01LogArgument_exact q11EdgeS005G033082F01AtanArgument_exact q11EdgeS005G033082F01LogValue_exact q11EdgeS005G033082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F01U = N3.frac (280219366634343272428309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 198130364968397742205000 ≤ (280219366634343272428309 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G033082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082F01LogValue.lo = N3.frac (831001280199) (1099511627776) := by simp only [q11EdgeS005G033082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082F01LogValue.hi = N3.frac (831001280201) (1099511627776) := by simp only [q11EdgeS005G033082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (831001280199 : Int) * (2199023255552 : Int) = (831001280199 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) = N3.frac (831001280199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (831001280201 : Int) * (2199023255552 : Int) = (831001280201 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) = N3.frac (831001280201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082F01AtanValue.lo = N3.frac (726834258773) (549755813888) := by simp only [q11EdgeS005G033082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082F01AtanValue.hi = N3.frac (363417129387) (274877906944) := by simp only [q11EdgeS005G033082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((831001280199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1368021975353 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) - (1 : Rat)) = N3.frac (-1368021975353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (280219366634343272428309 : Int) * (-1368021975353 : Int) * (435693280196511936660845530972160000 : Int) = (-383346251475280822797261499257468077 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) - (1 : Rat))) = N3.frac (-383346251475280822797261499257468077) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (726834258773 : Int) * (170192687576762475258142785536 : Int) = (80816712564713451756336484375 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.lo) = N3.frac (80816712564713451756336484375) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-383346251475280822797261499257468077 : Int) * 170192687576762475258142785536 + (80816712564713451756336484375 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (-176455467309614386301040099257468077 : Int) * 435693280196511936660845530972160000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.lo)) = N3.frac (-176455467309614386301040099257468077) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((831001280201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1368021975351 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1368021975351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (280219366634343272428309 : Int) * (-1368021975351 : Int) * (435693280196511936660845530972160000 : Int) = (-383346251474720384063992812712611459 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) - (1 : Rat))) = N3.frac (-383346251474720384063992812712611459) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6545872599106249048390107136 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (363417129387 : Int) * (6545872599106249048390107136 : Int) = (3108335098647101606612578125 : Int) * 39626072993679548441 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.hi) = N3.frac (3108335098647101606612578125) (6545872599106249048390107136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6545872599106249048390107136 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-383346251474720384063992812712611459 : Int) * 6545872599106249048390107136 + (3108335098647101606612578125 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (-176455467308769301127859612712611459 : Int) * 435693280196511936660845530972160000 * 6545872599106249048390107136 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.hi)) = N3.frac (-176455467308769301127859612712611459) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt79 : (-445301423984 : Int) * 435693280196511936660845530972160000 ≤ (-176455467309614386301040099257468077 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-176455467309614386301040099257468077 : Int) * 1099511627776 < ((-445301423984 : Int)+1) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.lo))) = N3.frac (-445301423984) 1099511627776 := root129_rdn_cert (-445301423984 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt83 : ((-445301423981 : Int)-1) * 435693280196511936660845530972160000 < (-176455467308769301127859612712611459 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-176455467308769301127859612712611459 : Int) * 1099511627776 ≤ (-445301423981 : Int) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.hi))) = N3.frac (-445301423981) 1099511627776 := root129_rup_cert (-445301423981 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082F01.g.lo = N3.frac (-27831338999) (68719476736) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-445301423984 : Int) * 68719476736 = (-27831338999 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.lo))) = q11EdgeS005G033082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082F01.g.hi = N3.frac (-445301423981) (1099511627776) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-445301423981 : Int) * 1099511627776 = (-445301423981 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F01AtanValue.hi))) = q11EdgeS005G033082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082F01.l.lo = N3.frac (831001280199) (2199023255552) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (831001280199 : Int) * 2199023255552 = (831001280199 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.lo) = q11EdgeS005G033082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082F01.l.hi = N3.frac (831001280201) (2199023255552) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (831001280201 : Int) * 2199023255552 = (831001280201 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F01LogValue.hi) = q11EdgeS005G033082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082F01.a.lo = N3.frac (726834258773) (549755813888) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (726834258773 : Int) * 549755813888 = (726834258773 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082F01AtanValue.lo = q11EdgeS005G033082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082F01.a.hi = N3.frac (363417129387) (274877906944) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (363417129387 : Int) * 274877906944 = (363417129387 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082F01AtanValue.hi = q11EdgeS005G033082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082F01_exact : edge (q11EdgeS005G033082X + frequencyEdge 1) q11EdgeS005G033082Y = q11EdgeS005G033082F01 := by
  rw [q11EdgeS005G033082F01U_exact]
  exact q11EdgeS005G033082F01AtU_exact

end Li2Lean.P0.Q11Data
end
