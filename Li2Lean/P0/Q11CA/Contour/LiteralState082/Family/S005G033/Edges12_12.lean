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

def q11EdgeS005G033082F03U : Rat := ((676480096571138756838309 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082F03LogArgument : Rat := ((462689295791551091436285539658137055509969979481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082F03AtanArgument : Rat := ((676480096571138756838309 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082F03U_exact : q11EdgeS005G033082X + frequencyEdge 3 = q11EdgeS005G033082F03U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 2 + (7 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (676480096571138756838309 : Int) * 198130364968397742205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X + frequencyEdge 3) = N3.frac (676480096571138756838309) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082F03U = N3.frac (676480096571138756838309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (676480096571138756838309 : Int) * 198130364968397742205000 = (676480096571138756838309 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X + frequencyEdge 3) = q11EdgeS005G033082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082F03LogArgument_exact : q11EdgeS005G033082F03U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082F03LogArgument := by
  have hBridge1 : q11EdgeS005G033082F03U = N3.frac (676480096571138756838309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (676480096571138756838309 : Int) * (676480096571138756838309 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (457625321056897218436799337158137055509969979481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03U * q11EdgeS005G033082F03U) = N3.frac (457625321056897218436799337158137055509969979481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03U ^ 2) = (q11EdgeS005G033082F03U * q11EdgeS005G033082F03U) := pow_two q11EdgeS005G033082F03U
  have hBridge8 : (q11EdgeS005G033082F03U ^ 2) = N3.frac (457625321056897218436799337158137055509969979481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((457625321056897218436799337158137055509969979481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (462689295791551091436285539658137055509969979481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082F03U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (462689295791551091436285539658137055509969979481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082F03LogArgument = N3.frac (462689295791551091436285539658137055509969979481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (462689295791551091436285539658137055509969979481 : Int) * 39255641522510491257503812347741638262025000000 = (462689295791551091436285539658137055509969979481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082F03U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082F03AtanArgument_exact : q11EdgeS005G033082F03U / q11EdgeS005G033082Y = q11EdgeS005G033082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G033082F03U = N3.frac (676480096571138756838309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (676480096571138756838309 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (676480096571138756838309 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03U / q11EdgeS005G033082Y) = N3.frac (676480096571138756838309) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082F03AtanArgument = N3.frac (676480096571138756838309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (676480096571138756838309 : Int) * 71161609977950000000000 = (676480096571138756838309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F03U / q11EdgeS005G033082Y) = q11EdgeS005G033082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082F03LogK : Int := 4
def q11EdgeS005G033082F03LogDown : Rat := ((404983399391 : Rat) / 549755813888)
def q11EdgeS005G033082F03LogUp : Rat := ((809966798783 : Rat) / 1099511627776)
def q11EdgeS005G033082F03LogY : Rat := ((-144772414497 : Rat) / 954739213279)
theorem q11EdgeS005G033082F03LogK_exact : logRed q11EdgeS005G033082F03LogArgument = q11EdgeS005G033082F03LogK := by
  have hBridge1 : q11EdgeS005G033082F03LogArgument = N3.frac (462689295791551091436285539658137055509969979481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12365651565439240797562656012811837563830941079 : Int) * 462689295791551091436285539658137055509969979481 + (145748595435280332880674207251694915722897494662 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082F03LogArgument.num = (462689295791551091436285539658137055509969979481 : Int) ∧ q11EdgeS005G033082F03LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-12365651565439240797562656012811837563830941079) (145748595435280332880674207251694915722897494662) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 158 ≤ 462689295791551091436285539658137055509969979481 := by decide +kernel
  have hInt6 : (462689295791551091436285539658137055509969979481 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 462689295791551091436285539658137055509969979481 = 158 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (628090264360167860120060997563866212192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (462689295791551091436285539658137055509969979481 : Int) * 1 * (628090264360167860120060997563866212192400000000 : Int) = (462689295791551091436285539658137055509969979481 : Int) * 39255641522510491257503812347741638262025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F03LogArgument / pow2z (4 : Int)) = N3.frac (462689295791551091436285539658137055509969979481) (628090264360167860120060997563866212192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (628090264360167860120060997563866212192400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (462689295791551091436285539658137055509969979481 : Int) * 3 ≤ (4 : Int) * 628090264360167860120060997563866212192400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (628090264360167860120060997563866212192400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 628090264360167860120060997563866212192400000000 ≤ (462689295791551091436285539658137055509969979481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (158 : Int) - 154 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 462689295791551091436285539658137055509969979481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G033082F03LogDown_exact : rdn (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK) = q11EdgeS005G033082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogArgument = N3.frac (462689295791551091436285539658137055509969979481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (628090264360167860120060997563866212192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (462689295791551091436285539658137055509969979481 : Int) * 1 * (628090264360167860120060997563866212192400000000 : Int) = (462689295791551091436285539658137055509969979481 : Int) * 39255641522510491257503812347741638262025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK) = N3.frac (462689295791551091436285539658137055509969979481) (628090264360167860120060997563866212192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628090264360167860120060997563866212192400000000 : Nat) := by decide +kernel
  have hInt17 : (809966798782 : Int) * 628090264360167860120060997563866212192400000000 ≤ (462689295791551091436285539658137055509969979481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (462689295791551091436285539658137055509969979481 : Int) * 1099511627776 < ((809966798782 : Int)+1) * 628090264360167860120060997563866212192400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK)) = N3.frac (809966798782) 1099511627776 := root129_rdn_cert (809966798782 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F03LogDown = N3.frac (404983399391) (549755813888) := by simp only [q11EdgeS005G033082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (809966798782 : Int) * 549755813888 = (404983399391 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK)) = q11EdgeS005G033082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F03LogUp_exact : rup (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK) = q11EdgeS005G033082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G033082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogArgument = N3.frac (462689295791551091436285539658137055509969979481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (628090264360167860120060997563866212192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (462689295791551091436285539658137055509969979481 : Int) * 1 * (628090264360167860120060997563866212192400000000 : Int) = (462689295791551091436285539658137055509969979481 : Int) * 39255641522510491257503812347741638262025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK) = N3.frac (462689295791551091436285539658137055509969979481) (628090264360167860120060997563866212192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628090264360167860120060997563866212192400000000 : Nat) := by decide +kernel
  have hInt17 : ((809966798783 : Int)-1) * 628090264360167860120060997563866212192400000000 < (462689295791551091436285539658137055509969979481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (462689295791551091436285539658137055509969979481 : Int) * 1099511627776 ≤ (809966798783 : Int) * 628090264360167860120060997563866212192400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK)) = N3.frac (809966798783) 1099511627776 := root129_rup_cert (809966798783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082F03LogUp = N3.frac (809966798783) (1099511627776) := by simp only [q11EdgeS005G033082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (809966798783 : Int) * 1099511627776 = (809966798783 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082F03LogArgument / pow2z q11EdgeS005G033082F03LogK)) = q11EdgeS005G033082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082F03LogY_exact : logCoordinate q11EdgeS005G033082F03LogDown = q11EdgeS005G033082F03LogY := by
  have hBridge1 : q11EdgeS005G033082F03LogDown = N3.frac (404983399391) (549755813888) := by simp only [q11EdgeS005G033082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((404983399391 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-144772414497 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082F03LogDown - (1 : Rat)) = N3.frac (-144772414497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((404983399391 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (954739213279 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F03LogDown + (1 : Rat)) = N3.frac (954739213279) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-144772414497 : Int) * 549755813888 * (954739213279 : Int) = (-144772414497 : Int) * 549755813888 * (954739213279 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082F03LogDown - (1 : Rat)) / (q11EdgeS005G033082F03LogDown + (1 : Rat))) = N3.frac (-144772414497) (954739213279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082F03LogDown = ((q11EdgeS005G033082F03LogDown - (1 : Rat)) / (q11EdgeS005G033082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082F03LogDown = N3.frac (-144772414497) (954739213279) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-144772414497 : Int) * 954739213279 = (-144772414497 : Int) * 954739213279 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082F03LogDown = q11EdgeS005G033082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082F03LogH0 : Rat := ((244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092 : Rat) / 242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385)
def q11EdgeS005G033082F03LogH1 : Rat := ((269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569 : Rat) / 797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955)
def q11EdgeS005G033082F03LogH2 : Rat := ((59292800259326555548999572476295687524941774128248434326634752391253175392 : Rat) / 291587761452271066853083553731320186972918491806725193935507725805152683585)
def q11EdgeS005G033082F03LogH3 : Rat := ((9306222141204903326976843316599543930814694431415 : Rat) / 63977868462306886632945907905025311405286614994637)
def q11EdgeS005G033082F03LogH4 : Rat := ((10215428087092262931117332 : Rat) / 90241169571887781143252259)
def q11EdgeS005G033082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F03LogP1 : Rat := ((20959051999291175763009 : Rat) / 911526965372603849931841)
def q11EdgeS005G033082F03LogP2 : Rat := ((439281860708991431916593046734945873332734081 : Rat) / 830881408601388138090206596169159888380345649281)
def q11EdgeS005G033082F03LogP3 : Rat := ((9206931360945134659353295735334725185262032893370452630771273409729 : Rat) / 757370808966937835982035204496935550579009069627857646585734352740656321)
def q11EdgeS005G033082F03LogP4 : Rat := ((192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561 : Rat) / 690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961)
def q11EdgeS005G033082F03LogP5 : Rat := ((4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049 : Rat) / 629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201)
def q11EdgeS005G033082F03LogP6 : Rat := ((84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441 : Rat) / 573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041)
theorem q11EdgeS005G033082F03LogH6_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 6 0 = q11EdgeS005G033082F03LogH6 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082F03LogH5_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 5 1 = q11EdgeS005G033082F03LogH5 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20959051999291175763009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 911526965372603849931841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH6)) = q11EdgeS005G033082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 5 0 q11EdgeS005G033082F03LogH6 q11EdgeS005G033082F03LogH5 q11EdgeS005G033082F03LogH6_exact hBridge32
theorem q11EdgeS005G033082F03LogH4_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 4 2 = q11EdgeS005G033082F03LogH4 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH4 = N3.frac (10215428087092262931117332) (90241169571887781143252259) := by simp only [q11EdgeS005G033082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10026796619098642349250251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20959051999291175763009 : Int) * (1 : Int) * (10026796619098642349250251 : Int) = (20959051999291175763009 : Int) * 911526965372603849931841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH5) = N3.frac (20959051999291175763009) (10026796619098642349250251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10026796619098642349250251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90241169571887781143252259 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10026796619098642349250251 + (20959051999291175763009 : Int) * 9) * (90241169571887781143252259 : Int) = (10215428087092262931117332 : Int) * 9 * 10026796619098642349250251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH5)) = N3.frac (10215428087092262931117332) (90241169571887781143252259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90241169571887781143252259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90241169571887781143252259 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10215428087092262931117332 : Int) * 90241169571887781143252259 = (10215428087092262931117332 : Int) * 90241169571887781143252259 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH5)) = q11EdgeS005G033082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 4 1 q11EdgeS005G033082F03LogH5 q11EdgeS005G033082F03LogH4 q11EdgeS005G033082F03LogH5_exact hBridge32
theorem q11EdgeS005G033082F03LogH3_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 3 3 = q11EdgeS005G033082F03LogH3 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH3 = N3.frac (9306222141204903326976843316599543930814694431415) (63977868462306886632945907905025311405286614994637) := by simp only [q11EdgeS005G033082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F03LogH4 = N3.frac (10215428087092262931117332) (90241169571887781143252259) := by simp only [q11EdgeS005G033082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90241169571887781143252259 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9139695494615269518992272557860758772183802142091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20959051999291175763009 : Int) * (10215428087092262931117332 : Int) * (9139695494615269518992272557860758772183802142091 : Int) = (23789520941376258283510108391255022661556041332 : Int) * 911526965372603849931841 * 90241169571887781143252259 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH4) = N3.frac (23789520941376258283510108391255022661556041332) (9139695494615269518992272557860758772183802142091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9139695494615269518992272557860758772183802142091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63977868462306886632945907905025311405286614994637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9139695494615269518992272557860758772183802142091 + (23789520941376258283510108391255022661556041332 : Int) * 7) * (63977868462306886632945907905025311405286614994637 : Int) = (9306222141204903326976843316599543930814694431415 : Int) * 7 * 9139695494615269518992272557860758772183802142091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH4)) = N3.frac (9306222141204903326976843316599543930814694431415) (63977868462306886632945907905025311405286614994637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63977868462306886632945907905025311405286614994637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63977868462306886632945907905025311405286614994637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9306222141204903326976843316599543930814694431415 : Int) * 63977868462306886632945907905025311405286614994637 = (9306222141204903326976843316599543930814694431415 : Int) * 63977868462306886632945907905025311405286614994637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH4)) = q11EdgeS005G033082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 3 2 q11EdgeS005G033082F03LogH4 q11EdgeS005G033082F03LogH3 q11EdgeS005G033082F03LogH4_exact hBridge32
theorem q11EdgeS005G033082F03LogH2_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 2 4 = q11EdgeS005G033082F03LogH2 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH2 = N3.frac (59292800259326555548999572476295687524941774128248434326634752391253175392) (291587761452271066853083553731320186972918491806725193935507725805152683585) := by simp only [q11EdgeS005G033082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F03LogH3 = N3.frac (9306222141204903326976843316599543930814694431415) (63977868462306886632945907905025311405286614994637) := by simp only [q11EdgeS005G033082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63977868462306886632945907905025311405286614994637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58317552290454213370616710746264037394583698361345038787101545161030536717 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20959051999291175763009 : Int) * (9306222141204903326976843316599543930814694431415 : Int) * (58317552290454213370616710746264037394583698361345038787101545161030536717 : Int) = (195049593774468435676572346006330026071615153380679107906641446044527735 : Int) * 911526965372603849931841 * 63977868462306886632945907905025311405286614994637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH3) = N3.frac (195049593774468435676572346006330026071615153380679107906641446044527735) (58317552290454213370616710746264037394583698361345038787101545161030536717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58317552290454213370616710746264037394583698361345038787101545161030536717 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (291587761452271066853083553731320186972918491806725193935507725805152683585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58317552290454213370616710746264037394583698361345038787101545161030536717 + (195049593774468435676572346006330026071615153380679107906641446044527735 : Int) * 5) * (291587761452271066853083553731320186972918491806725193935507725805152683585 : Int) = (59292800259326555548999572476295687524941774128248434326634752391253175392 : Int) * 5 * 58317552290454213370616710746264037394583698361345038787101545161030536717 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH3)) = N3.frac (59292800259326555548999572476295687524941774128248434326634752391253175392) (291587761452271066853083553731320186972918491806725193935507725805152683585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291587761452271066853083553731320186972918491806725193935507725805152683585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (291587761452271066853083553731320186972918491806725193935507725805152683585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59292800259326555548999572476295687524941774128248434326634752391253175392 : Int) * 291587761452271066853083553731320186972918491806725193935507725805152683585 = (59292800259326555548999572476295687524941774128248434326634752391253175392 : Int) * 291587761452271066853083553731320186972918491806725193935507725805152683585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH3)) = q11EdgeS005G033082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 2 3 q11EdgeS005G033082F03LogH3 q11EdgeS005G033082F03LogH2 q11EdgeS005G033082F03LogH3_exact hBridge32
theorem q11EdgeS005G033082F03LogH1_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 1 5 = q11EdgeS005G033082F03LogH1 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH1 = N3.frac (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569) (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955) := by simp only [q11EdgeS005G033082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F03LogH2 = N3.frac (59292800259326555548999572476295687524941774128248434326634752391253175392) (291587761452271066853083553731320186972918491806725193935507725805152683585) := by simp only [q11EdgeS005G033082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (291587761452271066853083553731320186972918491806725193935507725805152683585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (265790107336379360436026813144365688320989375339017805776561874706535254876134338183449400489529985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20959051999291175763009 : Int) * (59292800259326555548999572476295687524941774128248434326634752391253175392 : Int) * (265790107336379360436026813144365688320989375339017805776561874706535254876134338183449400489529985 : Int) = (1242720883818810588829493674839926283137110445782242993642365199734532396973574139250459702674528 : Int) * 911526965372603849931841 * 291587761452271066853083553731320186972918491806725193935507725805152683585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH2) = N3.frac (1242720883818810588829493674839926283137110445782242993642365199734532396973574139250459702674528) (265790107336379360436026813144365688320989375339017805776561874706535254876134338183449400489529985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265790107336379360436026813144365688320989375339017805776561874706535254876134338183449400489529985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 265790107336379360436026813144365688320989375339017805776561874706535254876134338183449400489529985 + (1242720883818810588829493674839926283137110445782242993642365199734532396973574139250459702674528 : Int) * 3) * (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 : Int) = (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569 : Int) * 3 * 265790107336379360436026813144365688320989375339017805776561874706535254876134338183449400489529985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH2)) = N3.frac (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569) (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569 : Int) * 797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 = (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569 : Int) * 797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH2)) = q11EdgeS005G033082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 1 4 q11EdgeS005G033082F03LogH2 q11EdgeS005G033082F03LogH1 q11EdgeS005G033082F03LogH2_exact hBridge32
theorem q11EdgeS005G033082F03LogH0_exact : hsum (q11EdgeS005G033082F03LogY ^ 2) 0 6 = q11EdgeS005G033082F03LogH0 := by
  have hBridge1 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge8 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F03LogH0 = N3.frac (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092) (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385) := by simp only [q11EdgeS005G033082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F03LogH1 = N3.frac (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569) (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955) := by simp only [q11EdgeS005G033082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20959051999291175763009 : Int) * (269518269987835792202515294168885467170400706676364534757488970305738852067055060601200779597553569 : Int) * (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) = (1882949145144682884718150180340539785909484373102247864749472475713728893431216968066261291842210972373319243801108709707 : Int) * 911526965372603849931841 * 797370322009138081308080439433097064962968126017053417329685624119605764628403014550348201468589955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH1) = N3.frac (1882949145144682884718150180340539785909484373102247864749472475713728893431216968066261291842210972373319243801108709707) (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 + (1882949145144682884718150180340539785909484373102247864749472475713728893431216968066261291842210972373319243801108709707 : Int) * 1) * (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) = (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092 : Int) * 1 * 242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH1)) = N3.frac (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092) (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092 : Int) * 242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 = (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092 : Int) * 242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F03LogY ^ 2) * q11EdgeS005G033082F03LogH1)) = q11EdgeS005G033082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 0 5 q11EdgeS005G033082F03LogH1 q11EdgeS005G033082F03LogH0 q11EdgeS005G033082F03LogH1_exact hBridge32
theorem q11EdgeS005G033082F03LogP0_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F03LogP0 := by
  have hBridge1 : q11EdgeS005G033082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082F03LogP1_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F03LogP1 := by
  have hBridge1 : q11EdgeS005G033082F03LogP1 = N3.frac (20959051999291175763009) (911526965372603849931841) := by simp only [q11EdgeS005G033082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge10 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20959051999291175763009 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 1 * 911526965372603849931841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogP0 * (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20959051999291175763009 : Int) * 911526965372603849931841 = (20959051999291175763009 : Int) * 911526965372603849931841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F03LogP0 * (q11EdgeS005G033082F03LogY ^ 2)) = q11EdgeS005G033082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 0 q11EdgeS005G033082F03LogP0 q11EdgeS005G033082F03LogP1 q11EdgeS005G033082F03LogP0_exact hBridge19
theorem q11EdgeS005G033082F03LogP2_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F03LogP2 := by
  have hBridge1 : q11EdgeS005G033082F03LogP2 = N3.frac (439281860708991431916593046734945873332734081) (830881408601388138090206596169159888380345649281) := by simp only [q11EdgeS005G033082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F03LogP1 = N3.frac (20959051999291175763009) (911526965372603849931841) := by simp only [q11EdgeS005G033082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge10 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge9.trans hBridge8
  have hInt11 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (830881408601388138090206596169159888380345649281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20959051999291175763009 : Int) * (20959051999291175763009 : Int) * (830881408601388138090206596169159888380345649281 : Int) = (439281860708991431916593046734945873332734081 : Int) * 911526965372603849931841 * 911526965372603849931841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogP1 * (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (439281860708991431916593046734945873332734081) (830881408601388138090206596169159888380345649281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (830881408601388138090206596169159888380345649281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (830881408601388138090206596169159888380345649281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (439281860708991431916593046734945873332734081 : Int) * 830881408601388138090206596169159888380345649281 = (439281860708991431916593046734945873332734081 : Int) * 830881408601388138090206596169159888380345649281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F03LogP1 * (q11EdgeS005G033082F03LogY ^ 2)) = q11EdgeS005G033082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 1 q11EdgeS005G033082F03LogP1 q11EdgeS005G033082F03LogP2 q11EdgeS005G033082F03LogP1_exact hBridge19
theorem q11EdgeS005G033082F03LogP3_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F03LogP3 := by
  have hBridge1 : q11EdgeS005G033082F03LogP3 = N3.frac (9206931360945134659353295735334725185262032893370452630771273409729) (757370808966937835982035204496935550579009069627857646585734352740656321) := by simp only [q11EdgeS005G033082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F03LogP2 = N3.frac (439281860708991431916593046734945873332734081) (830881408601388138090206596169159888380345649281) := by simp only [q11EdgeS005G033082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge10 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge9.trans hBridge8
  have hInt11 : (830881408601388138090206596169159888380345649281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (757370808966937835982035204496935550579009069627857646585734352740656321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (439281860708991431916593046734945873332734081 : Int) * (20959051999291175763009 : Int) * (757370808966937835982035204496935550579009069627857646585734352740656321 : Int) = (9206931360945134659353295735334725185262032893370452630771273409729 : Int) * 830881408601388138090206596169159888380345649281 * 911526965372603849931841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogP2 * (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (9206931360945134659353295735334725185262032893370452630771273409729) (757370808966937835982035204496935550579009069627857646585734352740656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (757370808966937835982035204496935550579009069627857646585734352740656321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (757370808966937835982035204496935550579009069627857646585734352740656321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9206931360945134659353295735334725185262032893370452630771273409729 : Int) * 757370808966937835982035204496935550579009069627857646585734352740656321 = (9206931360945134659353295735334725185262032893370452630771273409729 : Int) * 757370808966937835982035204496935550579009069627857646585734352740656321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F03LogP2 * (q11EdgeS005G033082F03LogY ^ 2)) = q11EdgeS005G033082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 2 q11EdgeS005G033082F03LogP2 q11EdgeS005G033082F03LogP3 q11EdgeS005G033082F03LogP2_exact hBridge19
theorem q11EdgeS005G033082F03LogP4_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F03LogP4 := by
  have hBridge1 : q11EdgeS005G033082F03LogP4 = N3.frac (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561) (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961) := by simp only [q11EdgeS005G033082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F03LogP3 = N3.frac (9206931360945134659353295735334725185262032893370452630771273409729) (757370808966937835982035204496935550579009069627857646585734352740656321) := by simp only [q11EdgeS005G033082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge10 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge9.trans hBridge8
  have hInt11 : (757370808966937835982035204496935550579009069627857646585734352740656321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9206931360945134659353295735334725185262032893370452630771273409729 : Int) * (20959051999291175763009 : Int) * (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 : Int) = (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561 : Int) * 757370808966937835982035204496935550579009069627857646585734352740656321 * 911526965372603849931841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogP3 * (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561) (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561 : Int) * 690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 = (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561 : Int) * 690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F03LogP3 * (q11EdgeS005G033082F03LogY ^ 2)) = q11EdgeS005G033082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 3 q11EdgeS005G033082F03LogP3 q11EdgeS005G033082F03LogP4 q11EdgeS005G033082F03LogP3_exact hBridge19
theorem q11EdgeS005G033082F03LogP5_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F03LogP5 := by
  have hBridge1 : q11EdgeS005G033082F03LogP5 = N3.frac (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049) (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201) := by simp only [q11EdgeS005G033082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F03LogP4 = N3.frac (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561) (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961) := by simp only [q11EdgeS005G033082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge10 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge9.trans hBridge8
  have hInt11 : (690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192968553147953750375437567396728894012516770180431740367827064352416660385507394658914561 : Int) * (20959051999291175763009 : Int) * (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 : Int) = (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049 : Int) * 690363915159426910223446267907443346288284091789656638380680194042948713963985293982985455816961 * 911526965372603849931841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogP4 * (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049) (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049 : Int) * 629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 = (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049 : Int) * 629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F03LogP4 * (q11EdgeS005G033082F03LogY ^ 2)) = q11EdgeS005G033082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 4 q11EdgeS005G033082F03LogP4 q11EdgeS005G033082F03LogP5 q11EdgeS005G033082F03LogP4_exact hBridge19
theorem q11EdgeS005G033082F03LogP6_exact : (q11EdgeS005G033082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F03LogP6 := by
  have hBridge1 : q11EdgeS005G033082F03LogP6 = N3.frac (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441) (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041) := by simp only [q11EdgeS005G033082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F03LogP5 = N3.frac (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049) (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201) := by simp only [q11EdgeS005G033082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge10 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge9.trans hBridge8
  have hInt11 : (629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4044437939655945560265459949578719106013084140596012720793050339004463878111948336216038892622678577602915274049 : Int) * (20959051999291175763009 : Int) * (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 : Int) = (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441 : Int) * 629285324588022155257726764875757795268128573556401565430160230137988119994005609158699834666346997532183258216821755201 * 911526965372603849931841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F03LogP5 * (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441) (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441 : Int) * 573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 = (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441 : Int) * 573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F03LogP5 * (q11EdgeS005G033082F03LogY ^ 2)) = q11EdgeS005G033082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03LogY ^ 2) 5 q11EdgeS005G033082F03LogP5 q11EdgeS005G033082F03LogP6 q11EdgeS005G033082F03LogP5_exact hBridge19
def q11EdgeS005G033082F03LogPositive : QI := ⟨((2712451858823 : Rat) / 1099511627776), ((2712451858927 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F03LogPositive_exact : logPos q11EdgeS005G033082F03LogArgument q11EdgeS005G033082F03LogK = q11EdgeS005G033082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082F03LogArgument q11EdgeS005G033082F03LogK q11EdgeS005G033082F03LogDown q11EdgeS005G033082F03LogUp q11EdgeS005G033082F03LogY q11EdgeS005G033082F03LogH0 q11EdgeS005G033082F03LogP6 q11EdgeS005G033082F03LogPositive
    q11EdgeS005G033082F03LogDown_exact q11EdgeS005G033082F03LogUp_exact q11EdgeS005G033082F03LogY_exact q11EdgeS005G033082F03LogH0_exact q11EdgeS005G033082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03LogDown = N3.frac (404983399391) (549755813888) := by simp only [q11EdgeS005G033082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F03LogUp = N3.frac (809966798783) (1099511627776) := by simp only [q11EdgeS005G033082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F03LogY = N3.frac (-144772414497) (954739213279) := by simp only [q11EdgeS005G033082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082F03LogH0 = N3.frac (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092) (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385) := by simp only [q11EdgeS005G033082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F03LogP6 = N3.frac (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441) (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041) := by simp only [q11EdgeS005G033082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (404983399391 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (954739213279 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-144772414497 : Int) * 1 < (0 : Int) * 954739213279 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082F03LogY) = N3.frac (144772414497) (954739213279) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-144772414497) (954739213279))
  have hInt18 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-144772414497 : Int) * (244157799111533212658942954657507290964138985192316850555361161078839155091123376494165697638385805022263873657277484462092 : Int) * (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) = (-35347314095650144596242536925554522200259911926979040348358350657240885856445381267179543080703563782684209830420215301091460107747724 : Int) * 954739213279 * 242274849966388529774224804477166751178229500819214602690611688603125426197692159526099436346543594049890554413476375752385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0) = N3.frac (-35347314095650144596242536925554522200259911926979040348358350657240885856445381267179543080703563782684209830420215301091460107747724) (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-35347314095650144596242536925554522200259911926979040348358350657240885856445381267179543080703563782684209830420215301091460107747724 : Int) * (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) = (-70694628191300289192485073851109044400519823853958080696716701314481771712890762534359086161407127565368419660840430602182920215495448 : Int) * 1 * 231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) = N3.frac (-70694628191300289192485073851109044400519823853958080696716701314481771712890762534359086161407127565368419660840430602182920215495448) (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (547648477860397332034759223663560139226944429649637028798929917644837814875001737965151902963646933387750660769879028241848935345146832661190101709216889439 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (144772414497 : Int) * (84767585085155029470138831174325953180149938280916303601742371609019122826509694005119719779402390987065885858755213947094997911853441 : Int) * (547648477860397332034759223663560139226944429649637028798929917644837814875001737965151902963646933387750660769879028241848935345146832661190101709216889439 : Int) = (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * 954739213279 * 573610542275233845181939731282199837956389327500895688492245914021655675792337864747459198262872457373770029871599282376676337019849769837255041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) = N3.frac (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177) (547648477860397332034759223663560139226944429649637028798929917644837814875001737965151902963646933387750660769879028241848935345146832661190101709216889439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (954739213279 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-144772414497 : Int) * (-144772414497 : Int) * (911526965372603849931841 : Int) = (20959051999291175763009 : Int) * 954739213279 * 954739213279 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) = N3.frac (20959051999291175763009) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082F03LogY ^ 2) = (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogY) := pow_two q11EdgeS005G033082F03LogY
  have hBridge39 : (q11EdgeS005G033082F03LogY ^ 2) = N3.frac (20959051999291175763009) (911526965372603849931841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 911526965372603849931841 - (20959051999291175763009 : Int) * 1) * (911526965372603849931841 : Int) = (890567913373312674168832 : Int) * 1 * 911526965372603849931841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2)) = N3.frac (890567913373312674168832) (911526965372603849931841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (547648477860397332034759223663560139226944429649637028798929917644837814875001737965151902963646933387750660769879028241848935345146832661190101709216889439 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (911526965372603849931841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (535056208667223434071615155779061012985708930556554133680726054815204635373100671757309302938441859744967509698506837917388299417320447073421393834150985728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (890567913373312674168832 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * 911526965372603849931841 * (535056208667223434071615155779061012985708930556554133680726054815204635373100671757309302938441859744967509698506837917388299417320447073421393834150985728 : Int) = (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * 547648477860397332034759223663560139226944429649637028798929917644837814875001737965151902963646933387750660769879028241848935345146832661190101709216889439 * (890567913373312674168832 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))) = N3.frac (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177) (535056208667223434071615155779061012985708930556554133680726054815204635373100671757309302938441859744967509698506837917388299417320447073421393834150985728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (535056208667223434071615155779061012985708930556554133680726054815204635373100671757309302938441859744967509698506837917388299417320447073421393834150985728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * (267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 : Int) = (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * 1 * 535056208667223434071615155779061012985708930556554133680726054815204635373100671757309302938441859744967509698506837917388299417320447073421393834150985728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2)))) = N3.frac (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177) (267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G033082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G033082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G033082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G033082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((809966798783 : Int) * 549755813888 - (404983399391 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082F03LogUp - q11EdgeS005G033082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (809966798782 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (404983399391 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (809966798782 : Int) = (1 : Int) * 1099511627776 * (404983399391 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F03LogUp - q11EdgeS005G033082F03LogDown) / q11EdgeS005G033082F03LogDown) = N3.frac (1) (809966798782) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-70694628191300289192485073851109044400519823853958080696716701314481771712890762534359086161407127565368419660840430602182920215495448 : Int) * 267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 - (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * 231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415) * (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) = (-31479183762238955067041993635386032051391234962936938304663915416845134933709728103237023755906117468388235056285114770089083124628689273972641751302817396513 : Int) * 231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 * 267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) = N3.frac (-31479183762238955067041993635386032051391234962936938304663915416845134933709728103237023755906117468388235056285114770089083124628689273972641751302817396513) (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-31479183762238955067041993635386032051391234962936938304663915416845134933709728103237023755906117468388235056285114770089083124628689273972641751302817396513 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640) * (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 : Int) = (24232177462236538973825236528196325431572146428210892763289143031384337470470450526122667153381291208410620732507754696524783025674301129937600692405596086160697295972785327 : Int) * 102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogK : Rat) * L2.lo)) = N3.frac (24232177462236538973825236528196325431572146428210892763289143031384337470470450526122667153381291208410620732507754696524783025674301129937600692405596086160697295972785327) (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-70694628191300289192485073851109044400519823853958080696716701314481771712890762534359086161407127565368419660840430602182920215495448 : Int) * 267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 + (12272007963857778967955189150904622158381282177413782729996540633988721273438815640297828112012132350932359393392200630008752466730195829967734177 : Int) * 231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415) * (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) = (-31479183752789508934871503830060536405194675900983351028055302714747798645538412722689135712876789822138893146067198037177088639521949874590390962227662080223 : Int) * 231309299654197544509492857318617780938799179924245835779503160216229699868546188711374741325024368994069653396775576261284246607920415 * 267528104333611717035807577889530506492854465278277066840363027407602317686550335878654651469220929872483754849253418958694149708660223536710696917075492864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) = N3.frac (-31479183752789508934871503830060536405194675900983351028055302714747798645538412722689135712876789822138893146067198037177088639521949874590390962227662080223) (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (809966798782 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-31479183752789508934871503830060536405194675900983351028055302714747798645538412722689135712876789822138893146067198037177088639521949874590390962227662080223 : Int) * 809966798782 + (1 : Int) * 102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640) * (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) = (-31479183752662345302580247182023189053677356525488152992178661995114243094785471301971145136290447563298388906549429643028582218799547341452340771252206356703 : Int) * 102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 * 809966798782 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogUp - q11EdgeS005G033082F03LogDown) / q11EdgeS005G033082F03LogDown)) = N3.frac (-31479183752662345302580247182023189053677356525488152992178661995114243094785471301971145136290447563298388906549429643028582218799547341452340771252206356703) (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-31479183752662345302580247182023189053677356525488152992178661995114243094785471301971145136290447563298388906549429643028582218799547341452340771252206356703 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640) * (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 : Int) = (24232177463149835650925774756616259231501672004554301566512204526045615100499977795817337467107044746765778042325858997888167834052233888051146107387623882339184546611012433 : Int) * 102998320168440511058785917487469244999748969132136670733539765551926892309321879313282040815650058000906245616962566299097247637834186061633618313074064752640 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogUp - q11EdgeS005G033082F03LogDown) / q11EdgeS005G033082F03LogDown)) + ((q11EdgeS005G033082F03LogK : Rat) * L2.hi)) = N3.frac (24232177463149835650925774756616259231501672004554301566512204526045615100499977795817337467107044746765778042325858997888167834052233888051146107387623882339184546611012433) (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2712451858823 : Int) * 9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 ≤ (24232177462236538973825236528196325431572146428210892763289143031384337470470450526122667153381291208410620732507754696524783025674301129937600692405596086160697295972785327 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (24232177462236538973825236528196325431572146428210892763289143031384337470470450526122667153381291208410620732507754696524783025674301129937600692405596086160697295972785327 : Int) * 1099511627776 < ((2712451858823 : Int)+1) * 9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogK : Rat) * L2.lo))) = N3.frac (2712451858823) 1099511627776 := root129_rdn_cert (2712451858823 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2712451858927 : Int)-1) * 9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 < (24232177463149835650925774756616259231501672004554301566512204526045615100499977795817337467107044746765778042325858997888167834052233888051146107387623882339184546611012433 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (24232177463149835650925774756616259231501672004554301566512204526045615100499977795817337467107044746765778042325858997888167834052233888051146107387623882339184546611012433 : Int) * 1099511627776 ≤ (2712451858927 : Int) * 9822685257762957673910705326792644977545639908994357179025627665703477126056850367859081346096998024073242723175293569478726161750238996661531287486464000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogUp - q11EdgeS005G033082F03LogDown) / q11EdgeS005G033082F03LogDown)) + ((q11EdgeS005G033082F03LogK : Rat) * L2.hi))) = N3.frac (2712451858927) 1099511627776 := root129_rup_cert (2712451858927 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082F03LogPositive.lo = N3.frac (2712451858823) (1099511627776) := by simp only [q11EdgeS005G033082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082F03LogPositive.hi = N3.frac (2712451858927) (1099511627776) := by simp only [q11EdgeS005G033082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2712451858823 : Int) * 1099511627776 = (2712451858823 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogK : Rat) * L2.lo))) = q11EdgeS005G033082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2712451858927 : Int) * 1099511627776 = (2712451858927 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082F03LogY * q11EdgeS005G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082F03LogY) * q11EdgeS005G033082F03LogP6) / ((1 : Rat) - (q11EdgeS005G033082F03LogY ^ 2))))) + ((q11EdgeS005G033082F03LogUp - q11EdgeS005G033082F03LogDown) / q11EdgeS005G033082F03LogDown)) + ((q11EdgeS005G033082F03LogK : Rat) * L2.hi))) = q11EdgeS005G033082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082F03LogValue : QI := ⟨((2712451858823 : Rat) / 1099511627776), ((2712451858927 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082F03LogValue_exact : logI q11EdgeS005G033082F03LogArgument = q11EdgeS005G033082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082F03LogArgument q11EdgeS005G033082F03LogK q11EdgeS005G033082F03LogPositive q11EdgeS005G033082F03LogValue q11EdgeS005G033082F03LogK_exact q11EdgeS005G033082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03LogArgument = N3.frac (462689295791551091436285539658137055509969979481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (462689295791551091436285539658137055509969979481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F03LogPositive.lo = N3.frac (2712451858823) (1099511627776) := by simp only [q11EdgeS005G033082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082F03LogPositive.hi = N3.frac (2712451858927) (1099511627776) := by simp only [q11EdgeS005G033082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082F03LogValue.lo = N3.frac (2712451858823) (1099511627776) := by simp only [q11EdgeS005G033082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082F03LogValue.hi = N3.frac (2712451858927) (1099511627776) := by simp only [q11EdgeS005G033082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2712451858823 : Int) * 1099511627776 = (2712451858823 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F03LogPositive.lo = q11EdgeS005G033082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2712451858927 : Int) * 1099511627776 = (2712451858927 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082F03LogPositive.hi = q11EdgeS005G033082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082F03AtanMagnitude : Rat := ((676480096571138756838309 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082F03AtanReduced : Rat := ((71161609977950000000000 : Rat) / 676480096571138756838309)
def q11EdgeS005G033082F03AtanRatio : Rat := ((71161609977950000000000 : Rat) / 676480096571138756838309)
def q11EdgeS005G033082F03AtanDown : Rat := ((115661965545 : Rat) / 1099511627776)
def q11EdgeS005G033082F03AtanUp : Rat := ((57830982773 : Rat) / 549755813888)
def q11EdgeS005G033082F03AtanIndex : Nat := 0
theorem q11EdgeS005G033082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082F03AtanArgument = q11EdgeS005G033082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082F03AtanArgument = N3.frac (676480096571138756838309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 71161609977950000000000 ≤ (676480096571138756838309 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G033082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082F03AtanMagnitude = N3.frac (676480096571138756838309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (676480096571138756838309 : Int) * 71161609977950000000000 = (676480096571138756838309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082F03AtanArgument = q11EdgeS005G033082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082F03AtanMagnitude = q11EdgeS005G033082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G033082F03AtanMagnitude = N3.frac (676480096571138756838309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (676480096571138756838309 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (676480096571138756838309 : Int) = (71161609977950000000000 : Int) * 1 * (676480096571138756838309 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082F03AtanMagnitude) = N3.frac (71161609977950000000000) (676480096571138756838309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082F03AtanReduced = N3.frac (71161609977950000000000) (676480096571138756838309) := by simp only [q11EdgeS005G033082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 676480096571138756838309 = (71161609977950000000000 : Int) * 676480096571138756838309 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082F03AtanMagnitude) = q11EdgeS005G033082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082F03AtanIndex_exact : atIdx q11EdgeS005G033082F03AtanReduced = q11EdgeS005G033082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G033082F03AtanReduced = N3.frac (71161609977950000000000) (676480096571138756838309) := by simp only [q11EdgeS005G033082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (676480096571138756838309 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (71161609977950000000000 : Int) * 8 < (1 : Int) * 676480096571138756838309 := by decide +kernel
  have hBridge13 : q11EdgeS005G033082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G033082F03AtanIndex]
theorem q11EdgeS005G033082F03AtanRatio_exact : (q11EdgeS005G033082F03AtanReduced - (q11EdgeS005G033082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082F03AtanReduced * ((q11EdgeS005G033082F03AtanIndex : Rat) / 4)) = q11EdgeS005G033082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G033082F03AtanReduced = N3.frac (71161609977950000000000) (676480096571138756838309) := by simp only [q11EdgeS005G033082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G033082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G033082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G033082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 1 - (0 : Int) * 676480096571138756838309) * (676480096571138756838309 : Int) = (71161609977950000000000 : Int) * 676480096571138756838309 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082F03AtanReduced - ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (71161609977950000000000) (676480096571138756838309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 676480096571138756838309 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F03AtanReduced * ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082F03AtanReduced * ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (71161609977950000000000 : Int) * 1 * (676480096571138756838309 : Int) = (71161609977950000000000 : Int) * 676480096571138756838309 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082F03AtanReduced - ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F03AtanReduced * ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (71161609977950000000000) (676480096571138756838309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082F03AtanRatio = N3.frac (71161609977950000000000) (676480096571138756838309) := by simp only [q11EdgeS005G033082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (676480096571138756838309 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (71161609977950000000000 : Int) * 676480096571138756838309 = (71161609977950000000000 : Int) * 676480096571138756838309 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082F03AtanReduced - ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F03AtanReduced * ((q11EdgeS005G033082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082F03AtanDown_exact : rdn q11EdgeS005G033082F03AtanRatio = q11EdgeS005G033082F03AtanDown := by
  have hBridge1 : q11EdgeS005G033082F03AtanRatio = N3.frac (71161609977950000000000) (676480096571138756838309) := by simp only [q11EdgeS005G033082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (676480096571138756838309 : Nat) := by decide +kernel
  have hInt3 : (115661965545 : Int) * 676480096571138756838309 ≤ (71161609977950000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (71161609977950000000000 : Int) * 1099511627776 < ((115661965545 : Int)+1) * 676480096571138756838309 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082F03AtanRatio) = N3.frac (115661965545) 1099511627776 := root129_rdn_cert (115661965545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115661965545 : Int) * 1099511627776 = (115661965545 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082F03AtanRatio) = q11EdgeS005G033082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082F03AtanUp_exact : rup q11EdgeS005G033082F03AtanRatio = q11EdgeS005G033082F03AtanUp := by
  have hBridge1 : q11EdgeS005G033082F03AtanRatio = N3.frac (71161609977950000000000) (676480096571138756838309) := by simp only [q11EdgeS005G033082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (676480096571138756838309 : Nat) := by decide +kernel
  have hInt3 : ((115661965546 : Int)-1) * 676480096571138756838309 < (71161609977950000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (71161609977950000000000 : Int) * 1099511627776 ≤ (115661965546 : Int) * 676480096571138756838309 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082F03AtanRatio) = N3.frac (115661965546) 1099511627776 := root129_rup_cert (115661965546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F03AtanUp = N3.frac (57830982773) (549755813888) := by simp only [q11EdgeS005G033082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115661965546 : Int) * 549755813888 = (57830982773 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082F03AtanRatio) = q11EdgeS005G033082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082F03AtanH0 : Rat := ((28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711 : Rat) / (11 * 2 ^ 400))
def q11EdgeS005G033082F03AtanH1 : Rat := ((23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971 : Rat) / (33 * 2 ^ 320))
def q11EdgeS005G033082F03AtanH2 : Rat := ((19283008840062657544504502099040790972979611275903904202075277602715878411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G033082F03AtanH3 : Rat := ((15939404870068054463512276421277971817901811367911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G033082F03AtanH4 : Rat := ((13177784803297326017444711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F03AtanP1 : Rat := ((13377690273732767147025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082F03AtanP2 : Rat := ((178962597059924278399797554467409157966350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082F03AtanP3 : Rat := ((2394106194050505328937301116013398674362224669396330923432075640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082F03AtanP4 : Rat := ((32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082F03AtanP5 : Rat := ((428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082F03AtanP6 : Rat := ((5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082F03AtanH6_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 6 0 = q11EdgeS005G033082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082F03AtanH5_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 5 1 = q11EdgeS005G033082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13377690273732767147025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH6)) = q11EdgeS005G033082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F03AtanDown ^ 2) 5 0 q11EdgeS005G033082F03AtanH6 q11EdgeS005G033082F03AtanH5 q11EdgeS005G033082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7ff0b0b55f95544 : q11EdgeS005G033082F03AtanH4 = N3.frac (13177784803297326017444711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanH4_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 4 2 = q11EdgeS005G033082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH4 = N3.frac (13177784803297326017444711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7ff0b0b55f95544
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13377690273732767147025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13377690273732767147025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH5) = N3.frac (-13377690273732767147025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13377690273732767147025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13177784803297326017444711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH5)) = N3.frac (13177784803297326017444711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13177784803297326017444711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13177784803297326017444711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH5)) = q11EdgeS005G033082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F03AtanDown ^ 2) 4 1 q11EdgeS005G033082F03AtanH5 q11EdgeS005G033082F03AtanH4 q11EdgeS005G033082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1eed67b5b482ba0 : q11EdgeS005G033082F03AtanH3 = N3.frac (15939404870068054463512276421277971817901811367911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanH3_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 3 3 = q11EdgeS005G033082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH3 = N3.frac (15939404870068054463512276421277971817901811367911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1eed67b5b482ba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F03AtanH4 = N3.frac (13177784803297326017444711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7ff0b0b55f95544
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13377690273732767147025 : Int) * (13177784803297326017444711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19587591510268233818322391228734485473349514975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH4) = N3.frac (-19587591510268233818322391228734485473349514975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19587591510268233818322391228734485473349514975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15939404870068054463512276421277971817901811367911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH4)) = N3.frac (15939404870068054463512276421277971817901811367911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15939404870068054463512276421277971817901811367911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15939404870068054463512276421277971817901811367911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH4)) = q11EdgeS005G033082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F03AtanDown ^ 2) 3 2 q11EdgeS005G033082F03AtanH4 q11EdgeS005G033082F03AtanH3 q11EdgeS005G033082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab9108ce6fba79d6 : q11EdgeS005G033082F03AtanH2 = N3.frac (19283008840062657544504502099040790972979611275903904202075277602715878411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanH2_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 2 4 = q11EdgeS005G033082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH2 = N3.frac (19283008840062657544504502099040790972979611275903904202075277602715878411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab9108ce6fba79d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F03AtanH3 = N3.frac (15939404870068054463512276421277971817901811367911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1eed67b5b482ba0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13377690273732767147025 : Int) * (15939404870068054463512276421277971817901811367911 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-30461774499914016182354081826262540224542317945580867452478122300587825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH3) = N3.frac (-30461774499914016182354081826262540224542317945580867452478122300587825) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-30461774499914016182354081826262540224542317945580867452478122300587825 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19283008840062657544504502099040790972979611275903904202075277602715878411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH3)) = N3.frac (19283008840062657544504502099040790972979611275903904202075277602715878411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19283008840062657544504502099040790972979611275903904202075277602715878411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19283008840062657544504502099040790972979611275903904202075277602715878411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH3)) = q11EdgeS005G033082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F03AtanDown ^ 2) 2 3 q11EdgeS005G033082F03AtanH3 q11EdgeS005G033082F03AtanH2 q11EdgeS005G033082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58fdb8c9e9b2a385 : q11EdgeS005G033082F03AtanH1 = N3.frac (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanH1_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 1 5 = q11EdgeS005G033082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH1 = N3.frac (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58fdb8c9e9b2a385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F03AtanH2 = N3.frac (19283008840062657544504502099040790972979611275903904202075277602715878411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab9108ce6fba79d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13377690273732767147025 : Int) * (19283008840062657544504502099040790972979611275903904202075277602715878411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-51592423961601836383487702085234445599967559196670084428992778321968115050942478363579052075455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH2) = N3.frac (-51592423961601836383487702085234445599967559196670084428992778321968115050942478363579052075455) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-51592423961601836383487702085234445599967559196670084428992778321968115050942478363579052075455 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH2)) = N3.frac (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH2)) = q11EdgeS005G033082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F03AtanDown ^ 2) 1 4 q11EdgeS005G033082F03AtanH2 q11EdgeS005G033082F03AtanH1 q11EdgeS005G033082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc569e65b57e227c : q11EdgeS005G033082F03AtanH0 = N3.frac (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanH0_exact : hsum (-q11EdgeS005G033082F03AtanDown ^ 2) 0 6 = q11EdgeS005G033082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge8 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (-13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F03AtanH0 = N3.frac (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc569e65b57e227c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F03AtanH1 = N3.frac (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58fdb8c9e9b2a385
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13377690273732767147025 : Int) * (23341080123245205397194775661609369923829847068333170216130479351078512638434218615161845800075971 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-104083246847718200708777325466047118418489900284070285373795526225066001523908162460417334206056504021094910265975545425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH1) = N3.frac (-104083246847718200708777325466047118418489900284070285373795526225066001523908162460417334206056504021094910265975545425) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-104083246847718200708777325466047118418489900284070285373795526225066001523908162460417334206056504021094910265975545425 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH1)) = N3.frac (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F03AtanDown ^ 2)) * q11EdgeS005G033082F03AtanH1)) = q11EdgeS005G033082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F03AtanDown ^ 2) 0 5 q11EdgeS005G033082F03AtanH1 q11EdgeS005G033082F03AtanH0 q11EdgeS005G033082F03AtanH1_exact hBridge33
theorem q11EdgeS005G033082F03AtanP0_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58937dcb0232f668 : q11EdgeS005G033082F03AtanP1 = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanP1_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP1 = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58937dcb0232f668
  have hBridge2 : q11EdgeS005G033082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge10 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13377690273732767147025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F03AtanP0 * (q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13377690273732767147025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13377690273732767147025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F03AtanP0 * (q11EdgeS005G033082F03AtanDown ^ 2)) = q11EdgeS005G033082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03AtanDown ^ 2) 0 q11EdgeS005G033082F03AtanP0 q11EdgeS005G033082F03AtanP1 q11EdgeS005G033082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_745dfd74b2a3ba3e : q11EdgeS005G033082F03AtanP2 = N3.frac (178962597059924278399797554467409157966350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanP2_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP2 = N3.frac (178962597059924278399797554467409157966350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_745dfd74b2a3ba3e
  have hBridge2 : q11EdgeS005G033082F03AtanP1 = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58937dcb0232f668
  have hBridge3 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge10 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13377690273732767147025 : Int) * (13377690273732767147025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (178962597059924278399797554467409157966350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F03AtanP1 * (q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (178962597059924278399797554467409157966350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178962597059924278399797554467409157966350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (178962597059924278399797554467409157966350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F03AtanP1 * (q11EdgeS005G033082F03AtanDown ^ 2)) = q11EdgeS005G033082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03AtanDown ^ 2) 1 q11EdgeS005G033082F03AtanP1 q11EdgeS005G033082F03AtanP2 q11EdgeS005G033082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c327d0df0e2ee807 : q11EdgeS005G033082F03AtanP3 = N3.frac (2394106194050505328937301116013398674362224669396330923432075640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanP3_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP3 = N3.frac (2394106194050505328937301116013398674362224669396330923432075640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c327d0df0e2ee807
  have hBridge2 : q11EdgeS005G033082F03AtanP2 = N3.frac (178962597059924278399797554467409157966350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_745dfd74b2a3ba3e
  have hBridge3 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge10 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178962597059924278399797554467409157966350625 : Int) * (13377690273732767147025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2394106194050505328937301116013398674362224669396330923432075640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F03AtanP2 * (q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (2394106194050505328937301116013398674362224669396330923432075640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2394106194050505328937301116013398674362224669396330923432075640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2394106194050505328937301116013398674362224669396330923432075640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F03AtanP2 * (q11EdgeS005G033082F03AtanDown ^ 2)) = q11EdgeS005G033082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03AtanDown ^ 2) 2 q11EdgeS005G033082F03AtanP2 q11EdgeS005G033082F03AtanP3 q11EdgeS005G033082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e443211fa4ca1f2 : q11EdgeS005G033082F03AtanP4 = N3.frac (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanP4_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP4 = N3.frac (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e443211fa4ca1f2
  have hBridge2 : q11EdgeS005G033082F03AtanP3 = N3.frac (2394106194050505328937301116013398674362224669396330923432075640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c327d0df0e2ee807
  have hBridge3 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge10 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2394106194050505328937301116013398674362224669396330923432075640625 : Int) * (13377690273732767147025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F03AtanP3 * (q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F03AtanP3 * (q11EdgeS005G033082F03AtanDown ^ 2)) = q11EdgeS005G033082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03AtanDown ^ 2) 3 q11EdgeS005G033082F03AtanP3 q11EdgeS005G033082F03AtanP4 q11EdgeS005G033082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ddc222d46854c57 : q11EdgeS005G033082F03AtanP5 = N3.frac (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanP5_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP5 = N3.frac (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ddc222d46854c57
  have hBridge2 : q11EdgeS005G033082F03AtanP4 = N3.frac (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e443211fa4ca1f2
  have hBridge3 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge10 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32027611146432817975148468385209433297571114126710261358712009313555411929179780437890625 : Int) * (13377690273732767147025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F03AtanP4 * (q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F03AtanP4 * (q11EdgeS005G033082F03AtanDown ^ 2)) = q11EdgeS005G033082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03AtanDown ^ 2) 4 q11EdgeS005G033082F03AtanP4 q11EdgeS005G033082F03AtanP5 q11EdgeS005G033082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_520421d51fbec439 : q11EdgeS005G033082F03AtanP6 = N3.frac (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanP6_exact : (q11EdgeS005G033082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G033082F03AtanP6 = N3.frac (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_520421d51fbec439
  have hBridge2 : q11EdgeS005G033082F03AtanP5 = N3.frac (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ddc222d46854c57
  have hBridge3 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115661965545 : Int) * (115661965545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13377690273732767147025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F03AtanDown ^ 2) = (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanDown) := pow_two q11EdgeS005G033082F03AtanDown
  have hBridge10 : (q11EdgeS005G033082F03AtanDown ^ 2) = N3.frac (13377690273732767147025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (428455462124529468919920886781144933422187733123242976028409563366851140404795741490838813760179643490244140625 : Int) * (13377690273732767147025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F03AtanP5 * (q11EdgeS005G033082F03AtanDown ^ 2)) = N3.frac (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F03AtanP5 * (q11EdgeS005G033082F03AtanDown ^ 2)) = q11EdgeS005G033082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F03AtanDown ^ 2) 5 q11EdgeS005G033082F03AtanP5 q11EdgeS005G033082F03AtanP6 q11EdgeS005G033082F03AtanP5_exact hBridge19
def q11EdgeS005G033082F03AtanSeries : QI := ⟨((51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Rat) / (143 * 2 ^ 520)), ((51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS005G033082F03AtanShifted : QI := ⟨((51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Rat) / (143 * 2 ^ 520)), ((51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS005G033082F03AtanPositive : QI := ⟨((68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989 : Rat) / (13637542724609375 * 2 ^ 520)), ((68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G033082F03AtanValue : QI := ⟨((805935339829 : Rat) / 549755813888), ((402967669915 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_83d7fd93f0bc4120 : q11EdgeS005G033082F03AtanSeries.lo = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab8a0a3ce03dd9d8 : q11EdgeS005G033082F03AtanSeries.hi = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanSeries_exact : atser q11EdgeS005G033082F03AtanRatio = q11EdgeS005G033082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082F03AtanRatio q11EdgeS005G033082F03AtanDown q11EdgeS005G033082F03AtanUp q11EdgeS005G033082F03AtanH0 q11EdgeS005G033082F03AtanP6 q11EdgeS005G033082F03AtanSeries
    q11EdgeS005G033082F03AtanDown_exact q11EdgeS005G033082F03AtanUp_exact q11EdgeS005G033082F03AtanH0_exact q11EdgeS005G033082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03AtanDown = N3.frac (115661965545) (1099511627776) := by simp only [q11EdgeS005G033082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F03AtanUp = N3.frac (57830982773) (549755813888) := by simp only [q11EdgeS005G033082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F03AtanH0 = N3.frac (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc569e65b57e227c
  have hBridge7 : q11EdgeS005G033082F03AtanP6 = N3.frac (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_520421d51fbec439
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115661965545 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (115661965545 : Int) * (28300665412108276285506333566567083499208273820837388355763457395722057840661344978465681551875459641773839981434246881711 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (3273310587795840677543574135855558975616565401444619515052097211474080084363069582912656426617961543217883922614991302515481372647495 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanH0) = N3.frac (3273310587795840677543574135855558975616565401444619515052097211474080084363069582912656426617961543217883922614991302515481372647495) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115661965545 : Int) * (5731744468390995877680150867232645692040561048209537545665497635773109772728746737106106796570525149185228960346134452971504150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) = N3.frac (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) / (13 : Rat)) = N3.frac (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((3273310587795840677543574135855558975616565401444619515052097211474080084363069582912656426617961543217883922614991302515481372647495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanH0) - ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) / (13 : Rat))) = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((3273310587795840677543574135855558975616565401444619515052097211474080084363069582912656426617961543217883922614991302515481372647495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (662944831215783706792478644136264135531988052700480615547146651644068381970855085738197697314030403967617936834490774373527535909304967041015625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (51443465907663586046492107516647700752624045629195959794924869771153945822877664153532378663703615710829775110905842369899582896255531960411819399425467750435 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanH0) + ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) / (13 : Rat))) = N3.frac (51443465907663586046492107516647700752624045629195959794924869771153945822877664153532378663703615710829775110905842369899582896255531960411819399425467750435) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((57830982773 : Int) * 1099511627776 - (115661965545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082F03AtanUp - q11EdgeS005G033082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((51443465907663586046492107516647700752624045629195959794924869771153945822877664153532378663703615710829775110905842369899582896255531960411819399425467750435 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanH0) + ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F03AtanUp - q11EdgeS005G033082F03AtanDown)) = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082F03AtanSeries.lo = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83d7fd93f0bc4120
  have hBridge52 : q11EdgeS005G033082F03AtanSeries.hi = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab8a0a3ce03dd9d8
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanH0) - ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) / (13 : Rat))) = q11EdgeS005G033082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanH0) + ((q11EdgeS005G033082F03AtanDown * q11EdgeS005G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F03AtanUp - q11EdgeS005G033082F03AtanDown)) = q11EdgeS005G033082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_487e628155bb6f04 : q11EdgeS005G033082F03AtanShifted.lo = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a40f479c583dd7a3 : q11EdgeS005G033082F03AtanShifted.hi = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanShifted_exact : atanS q11EdgeS005G033082F03AtanReduced = q11EdgeS005G033082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082F03AtanReduced q11EdgeS005G033082F03AtanRatio q11EdgeS005G033082F03AtanIndex q11EdgeS005G033082F03AtanSeries q11EdgeS005G033082F03AtanShifted
    q11EdgeS005G033082F03AtanIndex_exact q11EdgeS005G033082F03AtanRatio_exact q11EdgeS005G033082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03AtanSeries.lo = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83d7fd93f0bc4120
  have hBridge5 : q11EdgeS005G033082F03AtanSeries.hi = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab8a0a3ce03dd9d8
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G033082F03AtanSeries.lo) = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G033082F03AtanSeries.hi) = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G033082F03AtanShifted.lo = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_487e628155bb6f04
  have hBridge17 : q11EdgeS005G033082F03AtanShifted.hi = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a40f479c583dd7a3
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G033082F03AtanSeries.lo) = q11EdgeS005G033082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G033082F03AtanSeries.hi) = q11EdgeS005G033082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G033082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8beeca919c131538 : q11EdgeS005G033082F03AtanPositive.lo = N3.frac (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45636424a0799648 : q11EdgeS005G033082F03AtanPositive.hi = N3.frac (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F03AtanPositive_exact : atanP q11EdgeS005G033082F03AtanMagnitude = q11EdgeS005G033082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082F03AtanMagnitude q11EdgeS005G033082F03AtanReduced q11EdgeS005G033082F03AtanShifted q11EdgeS005G033082F03AtanPositive
    q11EdgeS005G033082F03AtanReduced_exact q11EdgeS005G033082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03AtanMagnitude = N3.frac (676480096571138756838309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (676480096571138756838309 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082F03AtanShifted.lo = N3.frac (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_487e628155bb6f04
  have hBridge24 : q11EdgeS005G033082F03AtanShifted.hi = N3.frac (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a40f479c583dd7a3
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (51443465908109996089187294405735269156484468410918009329325960645726805268104092312183605147380819483567854462781697621049944043329581020933957624224267245603 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F03AtanShifted.hi) = N3.frac (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (51443465907649001260205360275098266222453047818214256057765459197611908596541494649129019851817375361488866442018554775289224099219314354621814690150565406685 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F03AtanShifted.lo) = N3.frac (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082F03AtanPositive.lo = N3.frac (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8beeca919c131538
  have hBridge46 : q11EdgeS005G033082F03AtanPositive.hi = N3.frac (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45636424a0799648
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F03AtanShifted.hi) = q11EdgeS005G033082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F03AtanShifted.lo) = q11EdgeS005G033082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082F03AtanValue_exact : atanI q11EdgeS005G033082F03AtanArgument = q11EdgeS005G033082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082F03AtanArgument q11EdgeS005G033082F03AtanMagnitude q11EdgeS005G033082F03AtanPositive q11EdgeS005G033082F03AtanValue
    q11EdgeS005G033082F03AtanMagnitude_exact q11EdgeS005G033082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03AtanArgument = N3.frac (676480096571138756838309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71161609977950000000000 ≤ (676480096571138756838309 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G033082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F03AtanPositive.lo = N3.frac (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8beeca919c131538
  have hBridge10 : q11EdgeS005G033082F03AtanPositive.hi = N3.frac (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45636424a0799648
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1611870679658 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38038167303912111235799035945911794342474291038239497566633039938563988691313815288036188634053171181207483974056821320888241304403833707284330067590854069843059503964094464 rfl
  have hInt13 : (68622136967240376402942523587399216527617851703454779151098982434447369769629520271700716860552776475149809289114517124906350007026981897245678310222273706810676766026374989 : Int) * 1099511627776 < ((1611870679658 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8771318389002717505389576718722873534223690220176328922978026625210724597273030846794573686207258266050195608967287694543565464202327413378267876937222730156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS005G033082F03AtanPositive.lo) = N3.frac (1611870679658) 1099511627776 := root129_rdn_cert (1611870679658 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1611870679660 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39567493247791207839163855233533017046907551155152782889744194016194734869636561855687930871351563265065688683647456005230527726337344328922604009802141138188546876477800447 rfl
  have hInt17 : (68622136967284340296016187231630411587121163826598485601249884664511392630673556979551498967298315774229017958042626565630255892287823369209600242898932388592540475963859123 : Int) * 1099511627776 ≤ (1611870679660 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7241992445123620902024757431101650829790430103263043599866872547579978418950284279142831448908866182191990899376653010201279042268816791739993934725935661811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS005G033082F03AtanPositive.hi) = N3.frac (1611870679660) 1099511627776 := root129_rup_cert (1611870679660 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G033082F03AtanValue.lo = N3.frac (805935339829) (549755813888) := by simp only [q11EdgeS005G033082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G033082F03AtanValue.hi = N3.frac (402967669915) (274877906944) := by simp only [q11EdgeS005G033082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1611870679658 : Int) * 549755813888 = (805935339829 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G033082F03AtanPositive.lo) = q11EdgeS005G033082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1611870679660 : Int) * 274877906944 = (402967669915 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G033082F03AtanPositive.hi) = q11EdgeS005G033082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G033082F03 : EV := ⟨⟨((90964548849 : Rat) / 68719476736), ((1455432781763 : Rat) / 1099511627776)⟩, ⟨((2712451858823 : Rat) / 2199023255552), ((2712451858927 : Rat) / 2199023255552)⟩, ⟨((805935339829 : Rat) / 549755813888), ((402967669915 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G033082F03AtU_exact : edge q11EdgeS005G033082F03U q11EdgeS005G033082Y = q11EdgeS005G033082F03 := by
  refine q11Edge082_exact q11EdgeS005G033082F03U q11EdgeS005G033082Y q11EdgeS005G033082F03LogArgument q11EdgeS005G033082F03AtanArgument q11EdgeS005G033082F03LogValue q11EdgeS005G033082F03AtanValue q11EdgeS005G033082F03
    q11EdgeS005G033082F03LogArgument_exact q11EdgeS005G033082F03AtanArgument_exact q11EdgeS005G033082F03LogValue_exact q11EdgeS005G033082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F03U = N3.frac (676480096571138756838309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 198130364968397742205000 ≤ (676480096571138756838309 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G033082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082F03LogValue.lo = N3.frac (2712451858823) (1099511627776) := by simp only [q11EdgeS005G033082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082F03LogValue.hi = N3.frac (2712451858927) (1099511627776) := by simp only [q11EdgeS005G033082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2712451858823 : Int) * (2199023255552 : Int) = (2712451858823 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) = N3.frac (2712451858823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2712451858927 : Int) * (2199023255552 : Int) = (2712451858927 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) = N3.frac (2712451858927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082F03AtanValue.lo = N3.frac (805935339829) (549755813888) := by simp only [q11EdgeS005G033082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082F03AtanValue.hi = N3.frac (402967669915) (274877906944) := by simp only [q11EdgeS005G033082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2712451858823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (513428603271 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) - (1 : Rat)) = N3.frac (513428603271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (676480096571138756838309 : Int) * (513428603271 : Int) * (435693280196511936660845530972160000 : Int) = (347324231123150968213428289855508739 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) - (1 : Rat))) = N3.frac (347324231123150968213428289855508739) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (805935339829 : Int) * (170192687576762475258142785536 : Int) = (89611963000559203823078984375 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.lo) = N3.frac (89611963000559203823078984375) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (435693280196511936660845530972160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((347324231123150968213428289855508739 : Int) * 170192687576762475258142785536 + (89611963000559203823078984375 : Int) * 435693280196511936660845530972160000) * (435693280196511936660845530972160000 : Int) = (576730856404582530000510489855508739 : Int) * 435693280196511936660845530972160000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.lo)) = N3.frac (576730856404582530000510489855508739) (435693280196511936660845530972160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2712451858927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (513428603375 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) - (1 : Rat)) = N3.frac (513428603375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3485546241572095493286764247777280 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (676480096571138756838309 : Int) * (513428603375 : Int) * (3485546241572095493286764247777280 : Int) = (2778593849548039186054613764533543 : Int) * 198130364968397742205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) - (1 : Rat))) = N3.frac (2778593849548039186054613764533543) (3485546241572095493286764247777280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (85096343788381237629071392768 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (402967669915 : Int) * (85096343788381237629071392768 : Int) = (44805981500335196919334765625 : Int) * 39626072993679548441 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.hi) = N3.frac (44805981500335196919334765625) (85096343788381237629071392768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3485546241572095493286764247777280 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (85096343788381237629071392768 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3485546241572095493286764247777280 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2778593849548039186054613764533543 : Int) * 85096343788381237629071392768 + (44805981500335196919334765625 : Int) * 3485546241572095493286764247777280) * (3485546241572095493286764247777280 : Int) = (4613846851801768851870565764533543 : Int) * 3485546241572095493286764247777280 * 85096343788381237629071392768 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.hi)) = N3.frac (4613846851801768851870565764533543) (3485546241572095493286764247777280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (435693280196511936660845530972160000 : Nat) := by decide +kernel
  have hInt79 : (1455432781584 : Int) * 435693280196511936660845530972160000 ≤ (576730856404582530000510489855508739 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (576730856404582530000510489855508739 : Int) * 1099511627776 < ((1455432781584 : Int)+1) * 435693280196511936660845530972160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.lo))) = N3.frac (1455432781584) 1099511627776 := root129_rdn_cert (1455432781584 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3485546241572095493286764247777280 : Nat) := by decide +kernel
  have hInt83 : ((1455432781763 : Int)-1) * 3485546241572095493286764247777280 < (4613846851801768851870565764533543 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4613846851801768851870565764533543 : Int) * 1099511627776 ≤ (1455432781763 : Int) * 3485546241572095493286764247777280 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.hi))) = N3.frac (1455432781763) 1099511627776 := root129_rup_cert (1455432781763 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082F03.g.lo = N3.frac (90964548849) (68719476736) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1455432781584 : Int) * 68719476736 = (90964548849 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.lo))) = q11EdgeS005G033082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082F03.g.hi = N3.frac (1455432781763) (1099511627776) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1455432781763 : Int) * 1099511627776 = (1455432781763 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F03AtanValue.hi))) = q11EdgeS005G033082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082F03.l.lo = N3.frac (2712451858823) (2199023255552) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2712451858823 : Int) * 2199023255552 = (2712451858823 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.lo) = q11EdgeS005G033082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082F03.l.hi = N3.frac (2712451858927) (2199023255552) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2712451858927 : Int) * 2199023255552 = (2712451858927 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F03LogValue.hi) = q11EdgeS005G033082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082F03.a.lo = N3.frac (805935339829) (549755813888) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (805935339829 : Int) * 549755813888 = (805935339829 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082F03AtanValue.lo = q11EdgeS005G033082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082F03.a.hi = N3.frac (402967669915) (274877906944) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (402967669915 : Int) * 274877906944 = (402967669915 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082F03AtanValue.hi = q11EdgeS005G033082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082F03_exact : edge (q11EdgeS005G033082X + frequencyEdge 3) q11EdgeS005G033082Y = q11EdgeS005G033082F03 := by
  rw [q11EdgeS005G033082F03U_exact]
  exact q11EdgeS005G033082F03AtU_exact

end Li2Lean.P0.Q11Data
end
