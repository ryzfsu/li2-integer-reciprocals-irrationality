/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G018.Coordinates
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

def q11EdgeS005G018082F01U : Rat := ((39400929172353069613109 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082F01LogArgument : Rat := ((1938396515958076717966113461583196938944645881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082F01AtanArgument : Rat := ((39400929172353069613109 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082F01U_exact : q11EdgeS005G018082X + frequencyEdge 1 = q11EdgeS005G018082F01U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 2 + (3 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (39400929172353069613109 : Int) * 19719906039674818205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X + frequencyEdge 1) = N3.frac (39400929172353069613109) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082F01U = N3.frac (39400929172353069613109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39400929172353069613109 : Int) * 19719906039674818205000 = (39400929172353069613109 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X + frequencyEdge 1) = q11EdgeS005G018082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082F01LogArgument_exact : q11EdgeS005G018082F01U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082F01LogArgument := by
  have hBridge1 : q11EdgeS005G018082F01U = N3.frac (39400929172353069613109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39400929172353069613109 : Int) * (39400929172353069613109 : Int) * (388874694213603372713468659599799422025000000 : Int) = (1552433219644783147221910961583196938944645881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01U * q11EdgeS005G018082F01U) = N3.frac (1552433219644783147221910961583196938944645881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01U ^ 2) = (q11EdgeS005G018082F01U * q11EdgeS005G018082F01U) := pow_two q11EdgeS005G018082F01U
  have hBridge8 : (q11EdgeS005G018082F01U ^ 2) = N3.frac (1552433219644783147221910961583196938944645881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1552433219644783147221910961583196938944645881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (1938396515958076717966113461583196938944645881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082F01U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (1938396515958076717966113461583196938944645881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082F01LogArgument = N3.frac (1938396515958076717966113461583196938944645881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1938396515958076717966113461583196938944645881 : Int) * 388874694213603372713468659599799422025000000 = (1938396515958076717966113461583196938944645881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082F01U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082F01AtanArgument_exact : q11EdgeS005G018082F01U / q11EdgeS005G018082Y = q11EdgeS005G018082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G018082F01U = N3.frac (39400929172353069613109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (39400929172353069613109 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (39400929172353069613109 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01U / q11EdgeS005G018082Y) = N3.frac (39400929172353069613109) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082F01AtanArgument = N3.frac (39400929172353069613109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39400929172353069613109 : Int) * 19645948597950000000000 = (39400929172353069613109 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F01U / q11EdgeS005G018082Y) = q11EdgeS005G018082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082F01LogK : Int := 2
def q11EdgeS005G018082F01LogDown : Rat := ((1370164695883 : Rat) / 1099511627776)
def q11EdgeS005G018082F01LogUp : Rat := ((342541173971 : Rat) / 274877906944)
def q11EdgeS005G018082F01LogY : Rat := ((270653068107 : Rat) / 2469676323659)
theorem q11EdgeS005G018082F01LogK_exact : logRed q11EdgeS005G018082F01LogArgument = q11EdgeS005G018082F01LogK := by
  have hBridge1 : q11EdgeS005G018082F01LogArgument = N3.frac (1938396515958076717966113461583196938944645881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-185264895399979816487298205578818549736583479 : Int) * 1938396515958076717966113461583196938944645881 + (923476978873304090540496730039265575623816178 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082F01LogArgument.num = (1938396515958076717966113461583196938944645881 : Int) ∧ q11EdgeS005G018082F01LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (-185264895399979816487298205578818549736583479) (923476978873304090540496730039265575623816178) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1938396515958076717966113461583196938944645881 := by decide +kernel
  have hInt6 : (1938396515958076717966113461583196938944645881 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1938396515958076717966113461583196938944645881 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1555498776854413490853874638399197688100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1938396515958076717966113461583196938944645881 : Int) * 1 * (1555498776854413490853874638399197688100000000 : Int) = (1938396515958076717966113461583196938944645881 : Int) * 388874694213603372713468659599799422025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F01LogArgument / pow2z (2 : Int)) = N3.frac (1938396515958076717966113461583196938944645881) (1555498776854413490853874638399197688100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1555498776854413490853874638399197688100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1938396515958076717966113461583196938944645881 : Int) * 3 ≤ (4 : Int) * 1555498776854413490853874638399197688100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1555498776854413490853874638399197688100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1555498776854413490853874638399197688100000000 ≤ (1938396515958076717966113461583196938944645881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 148 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1938396515958076717966113461583196938944645881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G018082F01LogDown_exact : rdn (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK) = q11EdgeS005G018082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogArgument = N3.frac (1938396515958076717966113461583196938944645881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1555498776854413490853874638399197688100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1938396515958076717966113461583196938944645881 : Int) * 1 * (1555498776854413490853874638399197688100000000 : Int) = (1938396515958076717966113461583196938944645881 : Int) * 388874694213603372713468659599799422025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK) = N3.frac (1938396515958076717966113461583196938944645881) (1555498776854413490853874638399197688100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1555498776854413490853874638399197688100000000 : Nat) := by decide +kernel
  have hInt17 : (1370164695883 : Int) * 1555498776854413490853874638399197688100000000 ≤ (1938396515958076717966113461583196938944645881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1938396515958076717966113461583196938944645881 : Int) * 1099511627776 < ((1370164695883 : Int)+1) * 1555498776854413490853874638399197688100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK)) = N3.frac (1370164695883) 1099511627776 := root129_rdn_cert (1370164695883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F01LogDown = N3.frac (1370164695883) (1099511627776) := by simp only [q11EdgeS005G018082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1370164695883 : Int) * 1099511627776 = (1370164695883 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK)) = q11EdgeS005G018082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F01LogUp_exact : rup (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK) = q11EdgeS005G018082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogArgument = N3.frac (1938396515958076717966113461583196938944645881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1555498776854413490853874638399197688100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1938396515958076717966113461583196938944645881 : Int) * 1 * (1555498776854413490853874638399197688100000000 : Int) = (1938396515958076717966113461583196938944645881 : Int) * 388874694213603372713468659599799422025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK) = N3.frac (1938396515958076717966113461583196938944645881) (1555498776854413490853874638399197688100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1555498776854413490853874638399197688100000000 : Nat) := by decide +kernel
  have hInt17 : ((1370164695884 : Int)-1) * 1555498776854413490853874638399197688100000000 < (1938396515958076717966113461583196938944645881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1938396515958076717966113461583196938944645881 : Int) * 1099511627776 ≤ (1370164695884 : Int) * 1555498776854413490853874638399197688100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK)) = N3.frac (1370164695884) 1099511627776 := root129_rup_cert (1370164695884 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F01LogUp = N3.frac (342541173971) (274877906944) := by simp only [q11EdgeS005G018082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1370164695884 : Int) * 274877906944 = (342541173971 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082F01LogArgument / pow2z q11EdgeS005G018082F01LogK)) = q11EdgeS005G018082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F01LogY_exact : logCoordinate q11EdgeS005G018082F01LogDown = q11EdgeS005G018082F01LogY := by
  have hBridge1 : q11EdgeS005G018082F01LogDown = N3.frac (1370164695883) (1099511627776) := by simp only [q11EdgeS005G018082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1370164695883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (270653068107 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082F01LogDown - (1 : Rat)) = N3.frac (270653068107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1370164695883 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2469676323659 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F01LogDown + (1 : Rat)) = N3.frac (2469676323659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (270653068107 : Int) * 1099511627776 * (2469676323659 : Int) = (270653068107 : Int) * 1099511627776 * (2469676323659 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082F01LogDown - (1 : Rat)) / (q11EdgeS005G018082F01LogDown + (1 : Rat))) = N3.frac (270653068107) (2469676323659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082F01LogDown = ((q11EdgeS005G018082F01LogDown - (1 : Rat)) / (q11EdgeS005G018082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082F01LogDown = N3.frac (270653068107) (2469676323659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (270653068107 : Int) * 2469676323659 = (270653068107 : Int) * 2469676323659 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082F01LogDown = q11EdgeS005G018082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082F01LogH0 : Rat := ((3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372 : Rat) / 3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385)
def q11EdgeS005G018082F01LogH1 : Rat := ((536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089 : Rat) / 1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755)
def q11EdgeS005G018082F01LogH2 : Rat := ((17622826239023910343927841183799877247513460205081486693504512469537089979232 : Rat) / 87357653306816357086931640225623224019631611747800980103994125829001320735785)
def q11EdgeS005G018082F01LogH3 : Rat := ((413076339984615565325871183260735880785139293139335 : Rat) / 2864513531943954719431715593384037767061838120631997)
def q11EdgeS005G018082F01LogH4 : Rat := ((67751590329541762379702132 : Rat) / 603830813220541538591679819)
def q11EdgeS005G018082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F01LogP1 : Rat := ((73253083275732380563449 : Rat) / 6099301143641833723148281)
def q11EdgeS005G018082F01LogP2 : Rat := ((5366014209401382994432178417720667874714775601 : Rat) / 37201474440830580771840462251740750221582313254961)
def q11EdgeS005G018082F01LogP3 : Rat := ((393077085740042760901465952123411905174485483997367373969825977607849 : Rat) / 226902995602120408018004260326294088362679511033249298971413313841561872041)
def q11EdgeS005G018082F01LogP4 : Rat := ((28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201 : Rat) / 1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521)
def q11EdgeS005G018082F01LogP5 : Rat := ((2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249 : Rat) / 8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401)
def q11EdgeS005G018082F01LogP6 : Rat := ((154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801 : Rat) / 51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681)
theorem q11EdgeS005G018082F01LogH6_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 6 0 = q11EdgeS005G018082F01LogH6 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082F01LogH5_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 5 1 = q11EdgeS005G018082F01LogH5 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73253083275732380563449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6099301143641833723148281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH6)) = q11EdgeS005G018082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 5 0 q11EdgeS005G018082F01LogH6 q11EdgeS005G018082F01LogH5 q11EdgeS005G018082F01LogH6_exact hBridge32
theorem q11EdgeS005G018082F01LogH4_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 4 2 = q11EdgeS005G018082F01LogH4 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH4 = N3.frac (67751590329541762379702132) (603830813220541538591679819) := by simp only [q11EdgeS005G018082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67092312580060170954631091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73253083275732380563449 : Int) * (1 : Int) * (67092312580060170954631091 : Int) = (73253083275732380563449 : Int) * 6099301143641833723148281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH5) = N3.frac (73253083275732380563449) (67092312580060170954631091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67092312580060170954631091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (603830813220541538591679819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67092312580060170954631091 + (73253083275732380563449 : Int) * 9) * (603830813220541538591679819 : Int) = (67751590329541762379702132 : Int) * 9 * 67092312580060170954631091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH5)) = N3.frac (67751590329541762379702132) (603830813220541538591679819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (603830813220541538591679819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (603830813220541538591679819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67751590329541762379702132 : Int) * 603830813220541538591679819 = (67751590329541762379702132 : Int) * 603830813220541538591679819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH5)) = q11EdgeS005G018082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 4 1 q11EdgeS005G018082F01LogH5 q11EdgeS005G018082F01LogH4 q11EdgeS005G018082F01LogH5_exact hBridge32
theorem q11EdgeS005G018082F01LogH3_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 3 3 = q11EdgeS005G018082F01LogH3 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH3 = N3.frac (413076339984615565325871183260735880785139293139335) (2864513531943954719431715593384037767061838120631997) := by simp only [q11EdgeS005G018082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F01LogH4 = N3.frac (67751590329541762379702132) (603830813220541538591679819) := by simp only [q11EdgeS005G018082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (603830813220541538591679819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (409216218849136388490245084769148252437405445804571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73253083275732380563449 : Int) * (67751590329541762379702132 : Int) * (409216218849136388490245084769148252437405445804571 : Int) = (551445876497025262232299784512518335390549619252 : Int) * 6099301143641833723148281 * 603830813220541538591679819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH4) = N3.frac (551445876497025262232299784512518335390549619252) (409216218849136388490245084769148252437405445804571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (409216218849136388490245084769148252437405445804571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2864513531943954719431715593384037767061838120631997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 409216218849136388490245084769148252437405445804571 + (551445876497025262232299784512518335390549619252 : Int) * 7) * (2864513531943954719431715593384037767061838120631997 : Int) = (413076339984615565325871183260735880785139293139335 : Int) * 7 * 409216218849136388490245084769148252437405445804571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH4)) = N3.frac (413076339984615565325871183260735880785139293139335) (2864513531943954719431715593384037767061838120631997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2864513531943954719431715593384037767061838120631997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2864513531943954719431715593384037767061838120631997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (413076339984615565325871183260735880785139293139335 : Int) * 2864513531943954719431715593384037767061838120631997 = (413076339984615565325871183260735880785139293139335 : Int) * 2864513531943954719431715593384037767061838120631997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH4)) = q11EdgeS005G018082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 3 2 q11EdgeS005G018082F01LogH4 q11EdgeS005G018082F01LogH3 q11EdgeS005G018082F01LogH4_exact hBridge32
theorem q11EdgeS005G018082F01LogH2_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 2 4 = q11EdgeS005G018082F01LogH2 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH2 = N3.frac (17622826239023910343927841183799877247513460205081486693504512469537089979232) (87357653306816357086931640225623224019631611747800980103994125829001320735785) := by simp only [q11EdgeS005G018082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F01LogH3 = N3.frac (413076339984615565325871183260735880785139293139335) (2864513531943954719431715593384037767061838120631997) := by simp only [q11EdgeS005G018082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2864513531943954719431715593384037767061838120631997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17471530661363271417386328045124644803926322349560196020798825165800264147157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73253083275732380563449 : Int) * (413076339984615565325871183260735880785139293139335 : Int) * (17471530661363271417386328045124644803926322349560196020798825165800264147157 : Int) = (30259115532127785308302627735046488717427571104258134541137460747365166415 : Int) * 6099301143641833723148281 * 2864513531943954719431715593384037767061838120631997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH3) = N3.frac (30259115532127785308302627735046488717427571104258134541137460747365166415) (17471530661363271417386328045124644803926322349560196020798825165800264147157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17471530661363271417386328045124644803926322349560196020798825165800264147157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87357653306816357086931640225623224019631611747800980103994125829001320735785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17471530661363271417386328045124644803926322349560196020798825165800264147157 + (30259115532127785308302627735046488717427571104258134541137460747365166415 : Int) * 5) * (87357653306816357086931640225623224019631611747800980103994125829001320735785 : Int) = (17622826239023910343927841183799877247513460205081486693504512469537089979232 : Int) * 5 * 17471530661363271417386328045124644803926322349560196020798825165800264147157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH3)) = N3.frac (17622826239023910343927841183799877247513460205081486693504512469537089979232) (87357653306816357086931640225623224019631611747800980103994125829001320735785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87357653306816357086931640225623224019631611747800980103994125829001320735785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87357653306816357086931640225623224019631611747800980103994125829001320735785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17622826239023910343927841183799877247513460205081486693504512469537089979232 : Int) * 87357653306816357086931640225623224019631611747800980103994125829001320735785 = (17622826239023910343927841183799877247513460205081486693504512469537089979232 : Int) * 87357653306816357086931640225623224019631611747800980103994125829001320735785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH3)) = q11EdgeS005G018082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 2 3 q11EdgeS005G018082F01LogH3 q11EdgeS005G018082F01LogH2 q11EdgeS005G018082F01LogH3_exact hBridge32
theorem q11EdgeS005G018082F01LogH1_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 1 5 = q11EdgeS005G018082F01LogH1 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH1 = N3.frac (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089) (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755) := by simp only [q11EdgeS005G018082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F01LogH2 = N3.frac (17622826239023910343927841183799877247513460205081486693504512469537089979232) (87357653306816357086931640225623224019631611747800980103994125829001320735785) := by simp only [q11EdgeS005G018082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87357653306816357086931640225623224019631611747800980103994125829001320735785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (532820634720131824338828987527399313687999768384373565422248265678884732194041783534071130717577935585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73253083275732380563449 : Int) * (17622826239023910343927841183799877247513460205081486693504512469537089979232 : Int) * (532820634720131824338828987527399313687999768384373565422248265678884732194041783534071130717577935585 : Int) = (1290926358040980174550380193837336120648870828355623666139299671836823783760713336951993743868291168 : Int) * 6099301143641833723148281 * 87357653306816357086931640225623224019631611747800980103994125829001320735785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH2) = N3.frac (1290926358040980174550380193837336120648870828355623666139299671836823783760713336951993743868291168) (532820634720131824338828987527399313687999768384373565422248265678884732194041783534071130717577935585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (532820634720131824338828987527399313687999768384373565422248265678884732194041783534071130717577935585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 532820634720131824338828987527399313687999768384373565422248265678884732194041783534071130717577935585 + (1290926358040980174550380193837336120648870828355623666139299671836823783760713336951993743868291168 : Int) * 3) * (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 : Int) = (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089 : Int) * 3 * 532820634720131824338828987527399313687999768384373565422248265678884732194041783534071130717577935585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH2)) = N3.frac (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089) (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089 : Int) * 1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 = (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089 : Int) * 1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH2)) = q11EdgeS005G018082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 1 4 q11EdgeS005G018082F01LogH2 q11EdgeS005G018082F01LogH1 q11EdgeS005G018082F01LogH2_exact hBridge32
theorem q11EdgeS005G018082F01LogH0_exact : hsum (q11EdgeS005G018082F01LogY ^ 2) 0 6 = q11EdgeS005G018082F01LogH0 := by
  have hBridge1 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge8 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F01LogH0 = N3.frac (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372) (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385) := by simp only [q11EdgeS005G018082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F01LogH1 = N3.frac (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089) (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755) := by simp only [q11EdgeS005G018082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73253083275732380563449 : Int) * (536693413794254764862480128108911322049946380869440436420666164694395203545323923544927111949182809089 : Int) * (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) = (13104815778069213943943601453681261848979678707998300806638933544888169572517666532783695437651262999369974230950235472795987 : Int) * 6099301143641833723148281 * 1598461904160395473016486962582197941063999305153120696266744797036654196582125350602213392152733806755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH1) = N3.frac (13104815778069213943943601453681261848979678707998300806638933544888169572517666532783695437651262999369974230950235472795987) (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 + (13104815778069213943943601453681261848979678707998300806638933544888169572517666532783695437651262999369974230950235472795987 : Int) * 1) * (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) = (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372 : Int) * 1 * 3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH1)) = N3.frac (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372) (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372 : Int) * 3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 = (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372 : Int) * 3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F01LogY ^ 2) * q11EdgeS005G018082F01LogH1)) = q11EdgeS005G018082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 0 5 q11EdgeS005G018082F01LogH1 q11EdgeS005G018082F01LogH0 q11EdgeS005G018082F01LogH1_exact hBridge32
theorem q11EdgeS005G018082F01LogP0_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F01LogP0 := by
  have hBridge1 : q11EdgeS005G018082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082F01LogP1_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F01LogP1 := by
  have hBridge1 : q11EdgeS005G018082F01LogP1 = N3.frac (73253083275732380563449) (6099301143641833723148281) := by simp only [q11EdgeS005G018082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge10 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (73253083275732380563449 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 1 * 6099301143641833723148281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogP0 * (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73253083275732380563449 : Int) * 6099301143641833723148281 = (73253083275732380563449 : Int) * 6099301143641833723148281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F01LogP0 * (q11EdgeS005G018082F01LogY ^ 2)) = q11EdgeS005G018082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 0 q11EdgeS005G018082F01LogP0 q11EdgeS005G018082F01LogP1 q11EdgeS005G018082F01LogP0_exact hBridge19
theorem q11EdgeS005G018082F01LogP2_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F01LogP2 := by
  have hBridge1 : q11EdgeS005G018082F01LogP2 = N3.frac (5366014209401382994432178417720667874714775601) (37201474440830580771840462251740750221582313254961) := by simp only [q11EdgeS005G018082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F01LogP1 = N3.frac (73253083275732380563449) (6099301143641833723148281) := by simp only [q11EdgeS005G018082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge10 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge9.trans hBridge8
  have hInt11 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37201474440830580771840462251740750221582313254961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73253083275732380563449 : Int) * (73253083275732380563449 : Int) * (37201474440830580771840462251740750221582313254961 : Int) = (5366014209401382994432178417720667874714775601 : Int) * 6099301143641833723148281 * 6099301143641833723148281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogP1 * (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (5366014209401382994432178417720667874714775601) (37201474440830580771840462251740750221582313254961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37201474440830580771840462251740750221582313254961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37201474440830580771840462251740750221582313254961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5366014209401382994432178417720667874714775601 : Int) * 37201474440830580771840462251740750221582313254961 = (5366014209401382994432178417720667874714775601 : Int) * 37201474440830580771840462251740750221582313254961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F01LogP1 * (q11EdgeS005G018082F01LogY ^ 2)) = q11EdgeS005G018082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 1 q11EdgeS005G018082F01LogP1 q11EdgeS005G018082F01LogP2 q11EdgeS005G018082F01LogP1_exact hBridge19
theorem q11EdgeS005G018082F01LogP3_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F01LogP3 := by
  have hBridge1 : q11EdgeS005G018082F01LogP3 = N3.frac (393077085740042760901465952123411905174485483997367373969825977607849) (226902995602120408018004260326294088362679511033249298971413313841561872041) := by simp only [q11EdgeS005G018082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F01LogP2 = N3.frac (5366014209401382994432178417720667874714775601) (37201474440830580771840462251740750221582313254961) := by simp only [q11EdgeS005G018082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge10 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge9.trans hBridge8
  have hInt11 : (37201474440830580771840462251740750221582313254961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (226902995602120408018004260326294088362679511033249298971413313841561872041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5366014209401382994432178417720667874714775601 : Int) * (73253083275732380563449 : Int) * (226902995602120408018004260326294088362679511033249298971413313841561872041 : Int) = (393077085740042760901465952123411905174485483997367373969825977607849 : Int) * 37201474440830580771840462251740750221582313254961 * 6099301143641833723148281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogP2 * (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (393077085740042760901465952123411905174485483997367373969825977607849) (226902995602120408018004260326294088362679511033249298971413313841561872041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226902995602120408018004260326294088362679511033249298971413313841561872041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (226902995602120408018004260326294088362679511033249298971413313841561872041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (393077085740042760901465952123411905174485483997367373969825977607849 : Int) * 226902995602120408018004260326294088362679511033249298971413313841561872041 = (393077085740042760901465952123411905174485483997367373969825977607849 : Int) * 226902995602120408018004260326294088362679511033249298971413313841561872041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F01LogP2 * (q11EdgeS005G018082F01LogY ^ 2)) = q11EdgeS005G018082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 2 q11EdgeS005G018082F01LogP2 q11EdgeS005G018082F01LogP3 q11EdgeS005G018082F01LogP2_exact hBridge19
theorem q11EdgeS005G018082F01LogP4_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F01LogP4 := by
  have hBridge1 : q11EdgeS005G018082F01LogP4 = N3.frac (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201) (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521) := by simp only [q11EdgeS005G018082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F01LogP3 = N3.frac (393077085740042760901465952123411905174485483997367373969825977607849) (226902995602120408018004260326294088362679511033249298971413313841561872041) := by simp only [q11EdgeS005G018082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge10 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge9.trans hBridge8
  have hInt11 : (226902995602120408018004260326294088362679511033249298971413313841561872041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (393077085740042760901465952123411905174485483997367373969825977607849 : Int) * (73253083275732380563449 : Int) * (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 : Int) = (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201 : Int) * 226902995602120408018004260326294088362679511033249298971413313841561872041 * 6099301143641833723148281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogP3 * (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201) (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201 : Int) * 1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 = (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201 : Int) * 1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F01LogP3 * (q11EdgeS005G018082F01LogY ^ 2)) = q11EdgeS005G018082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 3 q11EdgeS005G018082F01LogP3 q11EdgeS005G018082F01LogP4 q11EdgeS005G018082F01LogP3_exact hBridge19
theorem q11EdgeS005G018082F01LogP5_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F01LogP5 := by
  have hBridge1 : q11EdgeS005G018082F01LogP5 = N3.frac (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249) (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401) := by simp only [q11EdgeS005G018082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F01LogP4 = N3.frac (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201) (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521) := by simp only [q11EdgeS005G018082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge10 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge9.trans hBridge8
  have hInt11 : (1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28794108495497549383909182860843824588059222233633836363608393065146718736030388707784911201 : Int) * (73253083275732380563449 : Int) * (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 : Int) = (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249 : Int) * 1383949700571770972308646720850387827761038359439931338759086404360739564140368268919665274591111521 * 6099301143641833723148281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogP4 * (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249) (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249 : Int) * 8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 = (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249 : Int) * 8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F01LogP4 * (q11EdgeS005G018082F01LogY ^ 2)) = q11EdgeS005G018082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 4 q11EdgeS005G018082F01LogP4 q11EdgeS005G018082F01LogP5 q11EdgeS005G018082F01LogP4_exact hBridge19
theorem q11EdgeS005G018082F01LogP6_exact : (q11EdgeS005G018082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F01LogP6 := by
  have hBridge1 : q11EdgeS005G018082F01LogP6 = N3.frac (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801) (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681) := by simp only [q11EdgeS005G018082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F01LogP5 = N3.frac (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249) (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401) := by simp only [q11EdgeS005G018082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge10 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge9.trans hBridge8
  have hInt11 : (8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2109257227471155192981868450039981529476464750923505854497978254084856067815274424973735202174727263553088811292249 : Int) * (73253083275732380563449 : Int) * (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 : Int) = (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801 : Int) * 8441125991440176033904278730676643811336232986498984416408193762749450093718742995673270468433047256064075799813267290445401 * 6099301143641833723148281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F01LogP5 * (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801) (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801 : Int) * 51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 = (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801 : Int) * 51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F01LogP5 * (q11EdgeS005G018082F01LogY ^ 2)) = q11EdgeS005G018082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01LogY ^ 2) 5 q11EdgeS005G018082F01LogP5 q11EdgeS005G018082F01LogP6 q11EdgeS005G018082F01LogP5_exact hBridge19
def q11EdgeS005G018082F01LogPositive : QI := ⟨((220776327793 : Rat) / 137438953472), ((1766210622347 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F01LogPositive_exact : logPos q11EdgeS005G018082F01LogArgument q11EdgeS005G018082F01LogK = q11EdgeS005G018082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082F01LogArgument q11EdgeS005G018082F01LogK q11EdgeS005G018082F01LogDown q11EdgeS005G018082F01LogUp q11EdgeS005G018082F01LogY q11EdgeS005G018082F01LogH0 q11EdgeS005G018082F01LogP6 q11EdgeS005G018082F01LogPositive
    q11EdgeS005G018082F01LogDown_exact q11EdgeS005G018082F01LogUp_exact q11EdgeS005G018082F01LogY_exact q11EdgeS005G018082F01LogH0_exact q11EdgeS005G018082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F01LogDown = N3.frac (1370164695883) (1099511627776) := by simp only [q11EdgeS005G018082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F01LogUp = N3.frac (342541173971) (274877906944) := by simp only [q11EdgeS005G018082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F01LogY = N3.frac (270653068107) (2469676323659) := by simp only [q11EdgeS005G018082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082F01LogH0 = N3.frac (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372) (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385) := by simp only [q11EdgeS005G018082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F01LogP6 = N3.frac (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801) (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681) := by simp only [q11EdgeS005G018082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1370164695883 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2469676323659 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2469676323659 ≤ (270653068107 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (270653068107 : Int) * (3262938322482536986997090912764189129213429378510107301123793532203426455654233719866992825784374456584039157159058142294275372 : Int) * (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) = (883124268023806412459870220223236876019631324920930753558936048509660078280950934226057168258298685494231064571725440018345409494128760804 : Int) * 2469676323659 * 3249833506704467773053147311310507867364449699802109000317154598658538286081716053334209130346723193584669182928107906821479385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0) = N3.frac (883124268023806412459870220223236876019631324920930753558936048509660078280950934226057168258298685494231064571725440018345409494128760804) (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (883124268023806412459870220223236876019631324920930753558936048509660078280950934226057168258298685494231064571725440018345409494128760804 : Int) * (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) = (1766248536047612824919740440446473752039262649841861507117872097019320156561901868452114336516597370988462129143450880036690818988257521608 : Int) * 1 * 8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) = N3.frac (1766248536047612824919740440446473752039262649841861507117872097019320156561901868452114336516597370988462129143450880036690818988257521608) (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (127151209984127040228349732477890162753792866598417885711971951545426538967925533077984317442359140499007775867580870152123839744421442711808305212745473187206779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (270653068107 : Int) * (154509595333884928008663705337504927204082417531137233570756379026432749976819360942383381690515081001862139760490789464374029956426406801 : Int) * (127151209984127040228349732477890162753792866598417885711971951545426538967925533077984317442359140499007775867580870152123839744421442711808305212745473187206779 : Int) = (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * 2469676323659 * 51484969413215873222363346933359540947710227172905866662846484038876500977940467923221673563801687554366396121963961148502936571886148139152457505681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) = N3.frac (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707) (127151209984127040228349732477890162753792866598417885711971951545426538967925533077984317442359140499007775867580870152123839744421442711808305212745473187206779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2469676323659 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (270653068107 : Int) * (270653068107 : Int) * (6099301143641833723148281 : Int) = (73253083275732380563449 : Int) * 2469676323659 * 2469676323659 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) = N3.frac (73253083275732380563449) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082F01LogY ^ 2) = (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogY) := pow_two q11EdgeS005G018082F01LogY
  have hBridge38 : (q11EdgeS005G018082F01LogY ^ 2) = N3.frac (73253083275732380563449) (6099301143641833723148281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6099301143641833723148281 - (73253083275732380563449 : Int) * 1) * (6099301143641833723148281 : Int) = (6026048060366101342584832 : Int) * 1 * 6099301143641833723148281 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2)) = N3.frac (6026048060366101342584832) (6099301143641833723148281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (127151209984127040228349732477890162753792866598417885711971951545426538967925533077984317442359140499007775867580870152123839744421442711808305212745473187206779 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6099301143641833723148281 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (125624114017847866973369446042062046104418437564552107931384926467724847647679248961287510948997450135895295810219805733492652058700215965279957855183994500415488 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6026048060366101342584832 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * 6099301143641833723148281 * (125624114017847866973369446042062046104418437564552107931384926467724847647679248961287510948997450135895295810219805733492652058700215965279957855183994500415488 : Int) = (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * 127151209984127040228349732477890162753792866598417885711971951545426538967925533077984317442359140499007775867580870152123839744421442711808305212745473187206779 * (6026048060366101342584832 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))) = N3.frac (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707) (125624114017847866973369446042062046104418437564552107931384926467724847647679248961287510948997450135895295810219805733492652058700215965279957855183994500415488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (125624114017847866973369446042062046104418437564552107931384926467724847647679248961287510948997450135895295810219805733492652058700215965279957855183994500415488 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * (62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 : Int) = (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * 1 * 125624114017847866973369446042062046104418437564552107931384926467724847647679248961287510948997450135895295810219805733492652058700215965279957855183994500415488 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2)))) = N3.frac (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707) (62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G018082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G018082F01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((342541173971 : Int) * 1099511627776 - (1370164695883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082F01LogUp - q11EdgeS005G018082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1370164695883 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1370164695883 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1370164695883 : Int) = (1 : Int) * 1099511627776 * (1370164695883 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082F01LogUp - q11EdgeS005G018082F01LogDown) / q11EdgeS005G018082F01LogDown) = N3.frac (1) (1370164695883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1766248536047612824919740440446473752039262649841861507117872097019320156561901868452114336516597370988462129143450880036690818988257521608 : Int) * 62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 - (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * 8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715) * (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) = (5321749282370991524840924833666958689095046528296929516631677493427604589074699717261000526819708314590016302396783649537984166565039034389028590425347639123177733 : Int) * 8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 * 62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) = N3.frac (5321749282370991524840924833666958689095046528296929516631677493427604589074699717261000526819708314590016302396783649537984166565039034389028590425347639123177733) (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5321749282370991524840924833666958689095046528296929516631677493427604589074699717261000526819708314590016302396783649537984166565039034389028590425347639123177733 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440) * (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 : Int) = (3704644150969385820983316296802793109432970518627115612578351705494066139457113023708565188330554015725082858460779876618032511441816028121797822205554903638100115891183038124021 : Int) * 24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogK : Rat) * L2.lo)) = N3.frac (3704644150969385820983316296802793109432970518627115612578351705494066139457113023708565188330554015725082858460779876618032511441816028121797822205554903638100115891183038124021) (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1766248536047612824919740440446473752039262649841861507117872097019320156561901868452114336516597370988462129143450880036690818988257521608 : Int) * 62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 + (41818496029086966825229649726770700484014595640496096470789493056145809432731393168375105107587955014307615506420866308647422379918734522244340995707 : Int) * 8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715) * (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) = (5321749282403191766783321798122385519384659967669620755274859487710112498727931990524203699559357145522859027757800513477928233622697549621566016007475781689872123 : Int) * 8026036867341726098344139597816695459288830520118898735718066034246564447440991310656352374294966868729493561437600900215720935562456269715 * 62812057008923933486684723021031023052209218782276053965692463233862423823839624480643755474498725067947647905109902866746326029350107982639978927591997250207744 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) = N3.frac (5321749282403191766783321798122385519384659967669620755274859487710112498727931990524203699559357145522859027757800513477928233622697549621566016007475781689872123) (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1370164695883 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5321749282403191766783321798122385519384659967669620755274859487710112498727931990524203699559357145522859027757800513477928233622697549621566016007475781689872123 : Int) * 1370164695883 + (1 : Int) * 24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440) * (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) = (5321749282420841208504523976195257332159511193269844615243882125842052257162982184598886768266730820910890430642202023835440969679594410172377291805930094773079803 : Int) * 24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 * 1370164695883 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogUp - q11EdgeS005G018082F01LogDown) / q11EdgeS005G018082F01LogDown)) = N3.frac (5321749282420841208504523976195257332159511193269844615243882125842052257162982184598886768266730820910890430642202023835440969679594410172377291805930094773079803) (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5321749282420841208504523976195257332159511193269844615243882125842052257162982184598886768266730820910890430642202023835440969679594410172377291805930094773079803 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440) * (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 : Int) = (3704644150974139857287023841742327303601939854345185546122740069415880126201217949248341066072499188718835320844124755062682826917421992876927004298524992482068970201623658344459 : Int) * 24182641948435714392373618363096943875100549231176280776791598345037033172178255425047845857682009151159844443467312603697335521299791573316391887122918941329981440 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogUp - q11EdgeS005G018082F01LogDown) / q11EdgeS005G018082F01LogDown)) + ((q11EdgeS005G018082F01LogK : Rat) * L2.hi)) = N3.frac (3704644150974139857287023841742327303601939854345185546122740069415880126201217949248341066072499188718835320844124755062682826917421992876927004298524992482068970201623658344459) (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1766210622344 : Int) * 2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 ≤ (3704644150969385820983316296802793109432970518627115612578351705494066139457113023708565188330554015725082858460779876618032511441816028121797822205554903638100115891183038124021 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3704644150969385820983316296802793109432970518627115612578351705494066139457113023708565188330554015725082858460779876618032511441816028121797822205554903638100115891183038124021 : Int) * 1099511627776 < ((1766210622344 : Int)+1) * 2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogK : Rat) * L2.lo))) = N3.frac (1766210622344) 1099511627776 := root129_rdn_cert (1766210622344 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1766210622347 : Int)-1) * 2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 < (3704644150974139857287023841742327303601939854345185546122740069415880126201217949248341066072499188718835320844124755062682826917421992876927004298524992482068970201623658344459 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (3704644150974139857287023841742327303601939854345185546122740069415880126201217949248341066072499188718835320844124755062682826917421992876927004298524992482068970201623658344459 : Int) * 1099511627776 ≤ (1766210622347 : Int) * 2306236452907153548467027508077330005178503916852596357039604029182151143281770269875320993202401080242142147394877682084783126955012471515311421119968313344000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogUp - q11EdgeS005G018082F01LogDown) / q11EdgeS005G018082F01LogDown)) + ((q11EdgeS005G018082F01LogK : Rat) * L2.hi))) = N3.frac (1766210622347) 1099511627776 := root129_rup_cert (1766210622347 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082F01LogPositive.lo = N3.frac (220776327793) (137438953472) := by simp only [q11EdgeS005G018082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082F01LogPositive.hi = N3.frac (1766210622347) (1099511627776) := by simp only [q11EdgeS005G018082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1766210622344 : Int) * 137438953472 = (220776327793 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogK : Rat) * L2.lo))) = q11EdgeS005G018082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1766210622347 : Int) * 1099511627776 = (1766210622347 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F01LogY * q11EdgeS005G018082F01LogP6) / ((1 : Rat) - (q11EdgeS005G018082F01LogY ^ 2))))) + ((q11EdgeS005G018082F01LogUp - q11EdgeS005G018082F01LogDown) / q11EdgeS005G018082F01LogDown)) + ((q11EdgeS005G018082F01LogK : Rat) * L2.hi))) = q11EdgeS005G018082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082F01LogValue : QI := ⟨((220776327793 : Rat) / 137438953472), ((1766210622347 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F01LogValue_exact : logI q11EdgeS005G018082F01LogArgument = q11EdgeS005G018082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082F01LogArgument q11EdgeS005G018082F01LogK q11EdgeS005G018082F01LogPositive q11EdgeS005G018082F01LogValue q11EdgeS005G018082F01LogK_exact q11EdgeS005G018082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F01LogArgument = N3.frac (1938396515958076717966113461583196938944645881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (1938396515958076717966113461583196938944645881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F01LogPositive.lo = N3.frac (220776327793) (137438953472) := by simp only [q11EdgeS005G018082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082F01LogPositive.hi = N3.frac (1766210622347) (1099511627776) := by simp only [q11EdgeS005G018082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082F01LogValue.lo = N3.frac (220776327793) (137438953472) := by simp only [q11EdgeS005G018082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082F01LogValue.hi = N3.frac (1766210622347) (1099511627776) := by simp only [q11EdgeS005G018082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (220776327793 : Int) * 137438953472 = (220776327793 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F01LogPositive.lo = q11EdgeS005G018082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1766210622347 : Int) * 1099511627776 = (1766210622347 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082F01LogPositive.hi = q11EdgeS005G018082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082F01AtanMagnitude : Rat := ((39400929172353069613109 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082F01AtanReduced : Rat := ((19645948597950000000000 : Rat) / 39400929172353069613109)
def q11EdgeS005G018082F01AtanRatio : Rat := ((-109031976453069613109 : Rat) / 98447806942656139226218)
def q11EdgeS005G018082F01AtanDown : Rat := ((-1217720635 : Rat) / 1099511627776)
def q11EdgeS005G018082F01AtanUp : Rat := ((-608860317 : Rat) / 549755813888)
def q11EdgeS005G018082F01AtanIndex : Nat := 2
theorem q11EdgeS005G018082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082F01AtanArgument = q11EdgeS005G018082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082F01AtanArgument = N3.frac (39400929172353069613109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 19645948597950000000000 ≤ (39400929172353069613109 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082F01AtanMagnitude = N3.frac (39400929172353069613109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (39400929172353069613109 : Int) * 19645948597950000000000 = (39400929172353069613109 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F01AtanArgument = q11EdgeS005G018082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082F01AtanMagnitude = q11EdgeS005G018082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G018082F01AtanMagnitude = N3.frac (39400929172353069613109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 19645948597950000000000 < (39400929172353069613109 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 19645948597950000000000 * (39400929172353069613109 : Int) = (19645948597950000000000 : Int) * 1 * (39400929172353069613109 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G018082F01AtanMagnitude) = N3.frac (19645948597950000000000) (39400929172353069613109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G018082F01AtanReduced = N3.frac (19645948597950000000000) (39400929172353069613109) := by simp only [q11EdgeS005G018082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (19645948597950000000000 : Int) * 39400929172353069613109 = (19645948597950000000000 : Int) * 39400929172353069613109 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G018082F01AtanMagnitude) = q11EdgeS005G018082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G018082F01AtanIndex_exact : atIdx q11EdgeS005G018082F01AtanReduced = q11EdgeS005G018082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G018082F01AtanReduced = N3.frac (19645948597950000000000) (39400929172353069613109) := by simp only [q11EdgeS005G018082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (39400929172353069613109 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 39400929172353069613109 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (39400929172353069613109 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 39400929172353069613109 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (39400929172353069613109 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (19645948597950000000000 : Int) * 8 < (5 : Int) * 39400929172353069613109 := by decide +kernel
  have hBridge37 : q11EdgeS005G018082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G018082F01AtanIndex]
theorem q11EdgeS005G018082F01AtanRatio_exact : (q11EdgeS005G018082F01AtanReduced - (q11EdgeS005G018082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082F01AtanReduced * ((q11EdgeS005G018082F01AtanIndex : Rat) / 4)) = q11EdgeS005G018082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G018082F01AtanReduced = N3.frac (19645948597950000000000) (39400929172353069613109) := by simp only [q11EdgeS005G018082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G018082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78801858344706139226218 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19645948597950000000000 : Int) * 2 - (1 : Int) * 39400929172353069613109) * (78801858344706139226218 : Int) = (-109031976453069613109 : Int) * 39400929172353069613109 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082F01AtanReduced - ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-109031976453069613109) (78801858344706139226218) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19645948597950000000000 : Int) * (1 : Int) * (39400929172353069613109 : Int) = (9822974298975000000000 : Int) * 39400929172353069613109 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F01AtanReduced * ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9822974298975000000000) (39400929172353069613109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 39400929172353069613109 + (9822974298975000000000 : Int) * 1) * (39400929172353069613109 : Int) = (49223903471328069613109 : Int) * 1 * 39400929172353069613109 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082F01AtanReduced * ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (49223903471328069613109) (39400929172353069613109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (78801858344706139226218 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39400929172353069613109 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98447806942656139226218 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49223903471328069613109 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-109031976453069613109 : Int) * 39400929172353069613109 * (98447806942656139226218 : Int) = (-109031976453069613109 : Int) * 78801858344706139226218 * (49223903471328069613109 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082F01AtanReduced - ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F01AtanReduced * ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-109031976453069613109) (98447806942656139226218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082F01AtanRatio = N3.frac (-109031976453069613109) (98447806942656139226218) := by simp only [q11EdgeS005G018082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (98447806942656139226218 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (98447806942656139226218 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-109031976453069613109 : Int) * 98447806942656139226218 = (-109031976453069613109 : Int) * 98447806942656139226218 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082F01AtanReduced - ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F01AtanReduced * ((q11EdgeS005G018082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082F01AtanDown_exact : rdn q11EdgeS005G018082F01AtanRatio = q11EdgeS005G018082F01AtanDown := by
  have hBridge1 : q11EdgeS005G018082F01AtanRatio = N3.frac (-109031976453069613109) (98447806942656139226218) := by simp only [q11EdgeS005G018082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (98447806942656139226218 : Nat) := by decide +kernel
  have hInt3 : (-1217720635 : Int) * 98447806942656139226218 ≤ (-109031976453069613109 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-109031976453069613109 : Int) * 1099511627776 < ((-1217720635 : Int)+1) * 98447806942656139226218 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082F01AtanRatio) = N3.frac (-1217720635) 1099511627776 := root129_rdn_cert (-1217720635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1217720635 : Int) * 1099511627776 = (-1217720635 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082F01AtanRatio) = q11EdgeS005G018082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082F01AtanUp_exact : rup q11EdgeS005G018082F01AtanRatio = q11EdgeS005G018082F01AtanUp := by
  have hBridge1 : q11EdgeS005G018082F01AtanRatio = N3.frac (-109031976453069613109) (98447806942656139226218) := by simp only [q11EdgeS005G018082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (98447806942656139226218 : Nat) := by decide +kernel
  have hInt3 : ((-1217720634 : Int)-1) * 98447806942656139226218 < (-109031976453069613109 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-109031976453069613109 : Int) * 1099511627776 ≤ (-1217720634 : Int) * 98447806942656139226218 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082F01AtanRatio) = N3.frac (-1217720634) 1099511627776 := root129_rup_cert (-1217720634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F01AtanUp = N3.frac (-608860317) (549755813888) := by simp only [q11EdgeS005G018082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1217720634 : Int) * 549755813888 = (-608860317 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082F01AtanRatio) = q11EdgeS005G018082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082F01AtanH0 : Rat := ((1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G018082F01AtanH1 : Rat := ((493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G018082F01AtanH2 : Rat := ((1224423943139200704600191206864479581091001126496954599669521207962258870893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G018082F01AtanH3 : Rat := ((144688524062013627784611403464834780854027096238799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G018082F01AtanH4 : Rat := ((13298170670169016778538911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F01AtanP1 : Rat := ((1482843544904803225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082F01AtanP2 : Rat := ((2198824978665843178381927675970400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082F01AtanP3 : Rat := ((3260513425990087222287492925731850944809588490042015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082F01AtanP4 : Rat := ((4834831286804845708557531533624162125048062821838523834991271123000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082F01AtanP5 : Rat := ((7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082F01AtanP6 : Rat := ((10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082F01AtanH6_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 6 0 = q11EdgeS005G018082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082F01AtanH5_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 5 1 = q11EdgeS005G018082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1482843544904803225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH6)) = q11EdgeS005G018082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F01AtanDown ^ 2) 5 0 q11EdgeS005G018082F01AtanH6 q11EdgeS005G018082F01AtanH5 q11EdgeS005G018082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed00ee635341d0a6 : q11EdgeS005G018082F01AtanH4 = N3.frac (13298170670169016778538911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanH4_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 4 2 = q11EdgeS005G018082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH4 = N3.frac (13298170670169016778538911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed00ee635341d0a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1482843544904803225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1482843544904803225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH5) = N3.frac (-1482843544904803225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1482843544904803225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298170670169016778538911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH5)) = N3.frac (13298170670169016778538911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298170670169016778538911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298170670169016778538911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH5)) = q11EdgeS005G018082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F01AtanDown ^ 2) 4 1 q11EdgeS005G018082F01AtanH5 q11EdgeS005G018082F01AtanH4 q11EdgeS005G018082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5f7cf0da4e00468 : q11EdgeS005G018082F01AtanH3 = N3.frac (144688524062013627784611403464834780854027096238799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanH3_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 3 3 = q11EdgeS005G018082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH3 = N3.frac (144688524062013627784611403464834780854027096238799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5f7cf0da4e00468
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F01AtanH4 = N3.frac (13298170670169016778538911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed00ee635341d0a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1482843544904803225 : Int) * (13298170670169016778538911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19719106537302507627853439605441701460787975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH4) = N3.frac (-19719106537302507627853439605441701460787975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19719106537302507627853439605441701460787975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688524062013627784611403464834780854027096238799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH4)) = N3.frac (144688524062013627784611403464834780854027096238799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688524062013627784611403464834780854027096238799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688524062013627784611403464834780854027096238799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH4)) = q11EdgeS005G018082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F01AtanDown ^ 2) 3 2 q11EdgeS005G018082F01AtanH4 q11EdgeS005G018082F01AtanH3 q11EdgeS005G018082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2b1e39cc147e69b : q11EdgeS005G018082F01AtanH2 = N3.frac (1224423943139200704600191206864479581091001126496954599669521207962258870893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanH2_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 2 4 = q11EdgeS005G018082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH2 = N3.frac (1224423943139200704600191206864479581091001126496954599669521207962258870893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2b1e39cc147e69b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F01AtanH3 = N3.frac (144688524062013627784611403464834780854027096238799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5f7cf0da4e00468
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1482843544904803225 : Int) * (144688524062013627784611403464834780854027096238799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-214550443927160206792230072590075489042807569867661750377906705326775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH3) = N3.frac (-214550443927160206792230072590075489042807569867661750377906705326775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-214550443927160206792230072590075489042807569867661750377906705326775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423943139200704600191206864479581091001126496954599669521207962258870893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH3)) = N3.frac (1224423943139200704600191206864479581091001126496954599669521207962258870893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423943139200704600191206864479581091001126496954599669521207962258870893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423943139200704600191206864479581091001126496954599669521207962258870893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH3)) = q11EdgeS005G018082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F01AtanDown ^ 2) 2 3 q11EdgeS005G018082F01AtanH3 q11EdgeS005G018082F01AtanH2 q11EdgeS005G018082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_690275b4d93729e8 : q11EdgeS005G018082F01AtanH1 = N3.frac (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanH1_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 1 5 = q11EdgeS005G018082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH1 = N3.frac (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_690275b4d93729e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F01AtanH2 = N3.frac (1224423943139200704600191206864479581091001126496954599669521207962258870893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2b1e39cc147e69b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1482843544904803225 : Int) * (1224423943139200704600191206864479581091001126496954599669521207962258870893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-363125828062169918131242010741817473865647751968104660302826306251496737106112413892169005985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH2) = N3.frac (-363125828062169918131242010741817473865647751968104660302826306251496737106112413892169005985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-363125828062169918131242010741817473865647751968104660302826306251496737106112413892169005985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH2)) = N3.frac (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH2)) = q11EdgeS005G018082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F01AtanDown ^ 2) 1 4 q11EdgeS005G018082F01AtanH2 q11EdgeS005G018082F01AtanH1 q11EdgeS005G018082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c4db8213648116e7 : q11EdgeS005G018082F01AtanH0 = N3.frac (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanH0_exact : hsum (-q11EdgeS005G018082F01AtanDown ^ 2) 0 6 = q11EdgeS005G018082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge8 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (-1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F01AtanH0 = N3.frac (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4db8213648116e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F01AtanH1 = N3.frac (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_690275b4d93729e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1482843544904803225 : Int) * (493412642171902166863331882883155796655750879016634821753106308580626505158590860942890349913343071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-731653751419028616225810497825082501295158644413709624173020466993964558421295188674538855505555461712454905172203975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH1) = N3.frac (-731653751419028616225810497825082501295158644413709624173020466993964558421295188674538855505555461712454905172203975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-731653751419028616225810497825082501295158644413709624173020466993964558421295188674538855505555461712454905172203975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH1)) = N3.frac (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F01AtanDown ^ 2)) * q11EdgeS005G018082F01AtanH1)) = q11EdgeS005G018082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F01AtanDown ^ 2) 0 5 q11EdgeS005G018082F01AtanH1 q11EdgeS005G018082F01AtanH0 q11EdgeS005G018082F01AtanH1_exact hBridge33
theorem q11EdgeS005G018082F01AtanP0_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cc7a26fc328823b5 : q11EdgeS005G018082F01AtanP1 = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanP1_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP1 = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc7a26fc328823b5
  have hBridge2 : q11EdgeS005G018082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge10 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1482843544904803225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F01AtanP0 * (q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1482843544904803225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1482843544904803225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F01AtanP0 * (q11EdgeS005G018082F01AtanDown ^ 2)) = q11EdgeS005G018082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01AtanDown ^ 2) 0 q11EdgeS005G018082F01AtanP0 q11EdgeS005G018082F01AtanP1 q11EdgeS005G018082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80c46b13b16e9ac5 : q11EdgeS005G018082F01AtanP2 = N3.frac (2198824978665843178381927675970400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanP2_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP2 = N3.frac (2198824978665843178381927675970400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80c46b13b16e9ac5
  have hBridge2 : q11EdgeS005G018082F01AtanP1 = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc7a26fc328823b5
  have hBridge3 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge10 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1482843544904803225 : Int) * (1482843544904803225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2198824978665843178381927675970400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F01AtanP1 * (q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (2198824978665843178381927675970400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2198824978665843178381927675970400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2198824978665843178381927675970400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F01AtanP1 * (q11EdgeS005G018082F01AtanDown ^ 2)) = q11EdgeS005G018082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01AtanDown ^ 2) 1 q11EdgeS005G018082F01AtanP1 q11EdgeS005G018082F01AtanP2 q11EdgeS005G018082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2245e8ee4bf61700 : q11EdgeS005G018082F01AtanP3 = N3.frac (3260513425990087222287492925731850944809588490042015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanP3_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP3 = N3.frac (3260513425990087222287492925731850944809588490042015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2245e8ee4bf61700
  have hBridge2 : q11EdgeS005G018082F01AtanP2 = N3.frac (2198824978665843178381927675970400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80c46b13b16e9ac5
  have hBridge3 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge10 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2198824978665843178381927675970400625 : Int) * (1482843544904803225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3260513425990087222287492925731850944809588490042015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F01AtanP2 * (q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (3260513425990087222287492925731850944809588490042015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3260513425990087222287492925731850944809588490042015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3260513425990087222287492925731850944809588490042015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F01AtanP2 * (q11EdgeS005G018082F01AtanDown ^ 2)) = q11EdgeS005G018082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01AtanDown ^ 2) 2 q11EdgeS005G018082F01AtanP2 q11EdgeS005G018082F01AtanP3 q11EdgeS005G018082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ff377ecf3eb29dd : q11EdgeS005G018082F01AtanP4 = N3.frac (4834831286804845708557531533624162125048062821838523834991271123000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanP4_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP4 = N3.frac (4834831286804845708557531533624162125048062821838523834991271123000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ff377ecf3eb29dd
  have hBridge2 : q11EdgeS005G018082F01AtanP3 = N3.frac (3260513425990087222287492925731850944809588490042015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2245e8ee4bf61700
  have hBridge3 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge10 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3260513425990087222287492925731850944809588490042015625 : Int) * (1482843544904803225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4834831286804845708557531533624162125048062821838523834991271123000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F01AtanP3 * (q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (4834831286804845708557531533624162125048062821838523834991271123000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4834831286804845708557531533624162125048062821838523834991271123000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4834831286804845708557531533624162125048062821838523834991271123000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F01AtanP3 * (q11EdgeS005G018082F01AtanDown ^ 2)) = q11EdgeS005G018082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01AtanDown ^ 2) 3 q11EdgeS005G018082F01AtanP3 q11EdgeS005G018082F01AtanP4 q11EdgeS005G018082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44ac7f8808a08e31 : q11EdgeS005G018082F01AtanP5 = N3.frac (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanP5_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP5 = N3.frac (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44ac7f8808a08e31
  have hBridge2 : q11EdgeS005G018082F01AtanP4 = N3.frac (4834831286804845708557531533624162125048062821838523834991271123000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ff377ecf3eb29dd
  have hBridge3 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge10 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4834831286804845708557531533624162125048062821838523834991271123000390625 : Int) * (1482843544904803225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F01AtanP4 * (q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F01AtanP4 * (q11EdgeS005G018082F01AtanDown ^ 2)) = q11EdgeS005G018082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01AtanDown ^ 2) 4 q11EdgeS005G018082F01AtanP4 q11EdgeS005G018082F01AtanP5 q11EdgeS005G018082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0b297ee64b8cf61 : q11EdgeS005G018082F01AtanP6 = N3.frac (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanP6_exact : (q11EdgeS005G018082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G018082F01AtanP6 = N3.frac (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0b297ee64b8cf61
  have hBridge2 : q11EdgeS005G018082F01AtanP5 = N3.frac (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44ac7f8808a08e31
  have hBridge3 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1217720635 : Int) * (-1217720635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1482843544904803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F01AtanDown ^ 2) = (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanDown) := pow_two q11EdgeS005G018082F01AtanDown
  have hBridge10 : (q11EdgeS005G018082F01AtanDown ^ 2) = N3.frac (1482843544904803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7169298364342348787482565529941272359199178473736017800409024476234229106699500113759765625 : Int) * (1482843544904803225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F01AtanP5 * (q11EdgeS005G018082F01AtanDown ^ 2)) = N3.frac (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F01AtanP5 * (q11EdgeS005G018082F01AtanDown ^ 2)) = q11EdgeS005G018082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F01AtanDown ^ 2) 5 q11EdgeS005G018082F01AtanP5 q11EdgeS005G018082F01AtanP6 q11EdgeS005G018082F01AtanP5_exact hBridge19
def q11EdgeS005G018082F01AtanSeries : QI := ⟨((-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215 : Rat) / (9009 * 2 ^ 520)), ((-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G018082F01AtanShifted : QI := ⟨((6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G018082F01AtanPositive : QI := ⟨((3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082F01AtanValue : QI := ⟨((304635152257 : Rat) / 274877906944), ((609270304515 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2bd7ff9d888f18f9 : q11EdgeS005G018082F01AtanSeries.lo = N3.frac (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f37056a3d35dfc6f : q11EdgeS005G018082F01AtanSeries.hi = N3.frac (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanSeries_exact : atser q11EdgeS005G018082F01AtanRatio = q11EdgeS005G018082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082F01AtanRatio q11EdgeS005G018082F01AtanDown q11EdgeS005G018082F01AtanUp q11EdgeS005G018082F01AtanH0 q11EdgeS005G018082F01AtanP6 q11EdgeS005G018082F01AtanSeries
    q11EdgeS005G018082F01AtanDown_exact q11EdgeS005G018082F01AtanUp_exact q11EdgeS005G018082F01AtanH0_exact q11EdgeS005G018082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F01AtanDown = N3.frac (-1217720635) (1099511627776) := by simp only [q11EdgeS005G018082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F01AtanUp = N3.frac (-608860317) (549755813888) := by simp only [q11EdgeS005G018082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F01AtanH0 = N3.frac (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4db8213648116e7
  have hBridge7 : q11EdgeS005G018082F01AtanP6 = N3.frac (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0b297ee64b8cf61
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1217720635 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-1217720635 : Int) * (1789498433860476233602935760387589403827984819272007480682022761062201808093112526583155555284280011629619185722208840705593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-2179109169212084620585375272003383214948685104894269187100862989685117660249293124997294563084551061279427259645831083106628556011555 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanH0) = N3.frac (-2179109169212084620585375272003383214948685104894269187100862989685117660249293124997294563084551061279427259645831083106628556011555) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082F01AtanDown) = N3.frac (1217720635) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1217720635) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1217720635 : Int) * (10630947801061615986358932495619419339748848101090002655992529208389399727886907242846510832802077812744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) = N3.frac (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) / (13 : Rat)) = N3.frac (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-2179109169212084620585375272003383214948685104894269187100862989685117660249293124997294563084551061279427259645831083106628556011555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanH0) - (((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) / (13 : Rat))) = N3.frac (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-2179109169212084620585375272003383214948685104894269187100862989685117660249293124997294563084551061279427259645831083106628556011555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12945524506960604693035150616487814036730248050177862226406909222895987163911271895945152378854125023454206014404296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-34246957399453149713777524953675565397957265243963836665106834798786761376010218093040522721583326170550935088112212443664802993312915247898637278600438493465 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanH0) + (((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) / (13 : Rat))) = N3.frac (-34246957399453149713777524953675565397957265243963836665106834798786761376010218093040522721583326170550935088112212443664802993312915247898637278600438493465) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-608860317 : Int) * 1099511627776 - (-1217720635 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082F01AtanUp - q11EdgeS005G018082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-34246957399453149713777524953675565397957265243963836665106834798786761376010218093040522721583326170550935088112212443664802993312915247898637278600438493465 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanH0) + (((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F01AtanUp - q11EdgeS005G018082F01AtanDown)) = N3.frac (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082F01AtanSeries.lo = N3.frac (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bd7ff9d888f18f9
  have hBridge53 : q11EdgeS005G018082F01AtanSeries.hi = N3.frac (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f37056a3d35dfc6f
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanH0) - (((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) / (13 : Rat))) = q11EdgeS005G018082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082F01AtanDown * q11EdgeS005G018082F01AtanH0) + (((-q11EdgeS005G018082F01AtanDown) * q11EdgeS005G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F01AtanUp - q11EdgeS005G018082F01AtanDown)) = q11EdgeS005G018082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ab833a22c6feaf43 : q11EdgeS005G018082F01AtanShifted.lo = N3.frac (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcb84947c714e767 : q11EdgeS005G018082F01AtanShifted.hi = N3.frac (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanShifted_exact : atanS q11EdgeS005G018082F01AtanReduced = q11EdgeS005G018082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082F01AtanReduced q11EdgeS005G018082F01AtanRatio q11EdgeS005G018082F01AtanIndex q11EdgeS005G018082F01AtanSeries q11EdgeS005G018082F01AtanShifted
    q11EdgeS005G018082F01AtanIndex_exact q11EdgeS005G018082F01AtanRatio_exact q11EdgeS005G018082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F01AtanSeries.lo = N3.frac (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bd7ff9d888f18f9
  have hBridge9 : q11EdgeS005G018082F01AtanSeries.hi = N3.frac (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f37056a3d35dfc6f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-34246957399453149713777524953675565415899762210611234769653553553238871630918341890587039767383302353484773297293235291444784190404732530406166814564793962215 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G018082F01AtanSeries.lo) = N3.frac (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-34246957371329317023980750941158755954750629995474715997838109700696616326745244098013254249919488488051935919933331621192050727647824435003929116276070297881 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G018082F01AtanSeries.hi) = N3.frac (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082F01AtanShifted.lo = N3.frac (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab833a22c6feaf43
  have hBridge21 : q11EdgeS005G018082F01AtanShifted.hi = N3.frac (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcb84947c714e767
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G018082F01AtanSeries.lo) = q11EdgeS005G018082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G018082F01AtanSeries.hi) = q11EdgeS005G018082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe5ffe3d8fba0e75 : q11EdgeS005G018082F01AtanPositive.lo = N3.frac (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50bc36405171b490 : q11EdgeS005G018082F01AtanPositive.hi = N3.frac (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F01AtanPositive_exact : atanP q11EdgeS005G018082F01AtanMagnitude = q11EdgeS005G018082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082F01AtanMagnitude q11EdgeS005G018082F01AtanReduced q11EdgeS005G018082F01AtanShifted q11EdgeS005G018082F01AtanPositive
    q11EdgeS005G018082F01AtanReduced_exact q11EdgeS005G018082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F01AtanMagnitude = N3.frac (39400929172353069613109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 19645948597950000000000 < (39400929172353069613109 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G018082F01AtanShifted.lo = N3.frac (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab833a22c6feaf43
  have hBridge24 : q11EdgeS005G018082F01AtanShifted.hi = N3.frac (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcb84947c714e767
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1364029641198866708645985848415776965020453510008512773779064783664166657728519123261590456972030969454453165511806276364102001875790787061889596641232905205236626805277439031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F01AtanShifted.hi) = N3.frac (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6820148205980923054757601411252804912476818796511776088839798322101752471171668159240236132293684436185125311621836831443070527311168751583885671226282549285161148156771007213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F01AtanShifted.lo) = N3.frac (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082F01AtanPositive.lo = N3.frac (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe5ffe3d8fba0e75
  have hBridge46 : q11EdgeS005G018082F01AtanPositive.hi = N3.frac (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50bc36405171b490
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F01AtanShifted.hi) = q11EdgeS005G018082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F01AtanShifted.lo) = q11EdgeS005G018082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082F01AtanValue_exact : atanI q11EdgeS005G018082F01AtanArgument = q11EdgeS005G018082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082F01AtanArgument q11EdgeS005G018082F01AtanMagnitude q11EdgeS005G018082F01AtanPositive q11EdgeS005G018082F01AtanValue
    q11EdgeS005G018082F01AtanMagnitude_exact q11EdgeS005G018082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F01AtanArgument = N3.frac (39400929172353069613109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 19645948597950000000000 ≤ (39400929172353069613109 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F01AtanPositive.lo = N3.frac (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe5ffe3d8fba0e75
  have hBridge10 : q11EdgeS005G018082F01AtanPositive.hi = N3.frac (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50bc36405171b490
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1218540609028 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44362322204138926875475241233869467318035738215081366316359251682791659821900781647734482938271538567681142900465320284211144091052550754785990875144466874081172486331826176 rfl
  have hInt13 : (3268244954493232677348607877157302726365433052777872537798491681670356773108421207260130732567946500842882199687764342517943841216155632019531157754490083623460357141151763401 : Int) * 1099511627776 < ((1218540609028 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2904635276449495283819407356638114608913937081065115702529137941835015277359070524846603543238135516609552670830053547687992682331135599846957679630124371525918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G018082F01AtanPositive.lo) = N3.frac (1218540609028) 1099511627776 := root129_rdn_cert (1218540609028 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1218540609030 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221811708294409134472551126152722584023035108249040126992704913990525397461679671393692464579543958517392378271927344635665805862530244471085504531588846205000089241839992831 rfl
  have hInt17 : (16341224772479573875289092156578934399719986082366950070953783325052869609734170923206314988835727197963909965030426439346589533491826315522523196412887098623367363338006725907 : Int) * 1099511627776 ≤ (1218540609030 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14523176284973761919001861863207197797136828988151945217234781053598509288443176861077997666302491317368776690380666995225353326248410508537632847994755345794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G018082F01AtanPositive.hi) = N3.frac (1218540609030) 1099511627776 := root129_rup_cert (1218540609030 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082F01AtanValue.lo = N3.frac (304635152257) (274877906944) := by simp only [q11EdgeS005G018082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082F01AtanValue.hi = N3.frac (609270304515) (549755813888) := by simp only [q11EdgeS005G018082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218540609028 : Int) * 274877906944 = (304635152257 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082F01AtanPositive.lo) = q11EdgeS005G018082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1218540609030 : Int) * 549755813888 = (609270304515 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082F01AtanPositive.hi) = q11EdgeS005G018082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082F01 : EV := ⟨⟨((195396167019 : Rat) / 274877906944), ((390792334041 : Rat) / 549755813888)⟩, ⟨((220776327793 : Rat) / 274877906944), ((1766210622347 : Rat) / 2199023255552)⟩, ⟨((304635152257 : Rat) / 274877906944), ((609270304515 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082F01AtU_exact : edge q11EdgeS005G018082F01U q11EdgeS005G018082Y = q11EdgeS005G018082F01 := by
  refine q11Edge082_exact q11EdgeS005G018082F01U q11EdgeS005G018082Y q11EdgeS005G018082F01LogArgument q11EdgeS005G018082F01AtanArgument q11EdgeS005G018082F01LogValue q11EdgeS005G018082F01AtanValue q11EdgeS005G018082F01
    q11EdgeS005G018082F01LogArgument_exact q11EdgeS005G018082F01AtanArgument_exact q11EdgeS005G018082F01LogValue_exact q11EdgeS005G018082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F01U = N3.frac (39400929172353069613109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (19719906039674818205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (39400929172353069613109 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082F01LogValue.lo = N3.frac (220776327793) (137438953472) := by simp only [q11EdgeS005G018082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082F01LogValue.hi = N3.frac (1766210622347) (1099511627776) := by simp only [q11EdgeS005G018082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (220776327793 : Int) * (274877906944 : Int) = (220776327793 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) = N3.frac (220776327793) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1766210622347 : Int) * (2199023255552 : Int) = (1766210622347 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) = N3.frac (1766210622347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082F01AtanValue.lo = N3.frac (304635152257) (274877906944) := by simp only [q11EdgeS005G018082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082F01AtanValue.hi = N3.frac (609270304515) (549755813888) := by simp only [q11EdgeS005G018082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((220776327793 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-54101579151 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) - (1 : Rat)) = N3.frac (-54101579151) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39400929172353069613109 : Int) * (-54101579151 : Int) * (5420566497318158250574107115520000 : Int) = (-2131652488241004516591429510690459 : Int) * 19719906039674818205000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) - (1 : Rat))) = N3.frac (-2131652488241004516591429510690459) (5420566497318158250574107115520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (304635152257 : Int) * (8469635152059622266522042368 : Int) = (9351322722452646762614296875 : Int) * 3943981207934963641 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.lo) = N3.frac (9351322722452646762614296875) (8469635152059622266522042368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2131652488241004516591429510690459 : Int) * 8469635152059622266522042368 + (9351322722452646762614296875 : Int) * 5420566497318158250574107115520000) * (5420566497318158250574107115520000 : Int) = (3853194054128689411481720489309541 : Int) * 5420566497318158250574107115520000 * 8469635152059622266522042368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.lo)) = N3.frac (3853194054128689411481720489309541) (5420566497318158250574107115520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1766210622347 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-432812633205 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) - (1 : Rat)) = N3.frac (-432812633205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (39400929172353069613109 : Int) * (-432812633205 : Int) * (8672906395709053200918571384832000 : Int) = (-3410643981161966669042875375336869 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) - (1 : Rat))) = N3.frac (-3410643981161966669042875375336869) (8672906395709053200918571384832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (609270304515 : Int) * (16939270304119244533044084736 : Int) = (18702645444935990319912890625 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.hi) = N3.frac (18702645444935990319912890625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3410643981161966669042875375336869 : Int) * 16939270304119244533044084736 + (18702645444935990319912890625 : Int) * 8672906395709053200918571384832000) * (8672906395709053200918571384832000 : Int) = (6165110486645260374752524624663131 : Int) * 8672906395709053200918571384832000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.hi)) = N3.frac (6165110486645260374752524624663131) (8672906395709053200918571384832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5420566497318158250574107115520000 : Nat) := by decide +kernel
  have hInt79 : (781584668076 : Int) * 5420566497318158250574107115520000 ≤ (3853194054128689411481720489309541 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3853194054128689411481720489309541 : Int) * 1099511627776 < ((781584668076 : Int)+1) * 5420566497318158250574107115520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.lo))) = N3.frac (781584668076) 1099511627776 := root129_rdn_cert (781584668076 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8672906395709053200918571384832000 : Nat) := by decide +kernel
  have hInt83 : ((781584668082 : Int)-1) * 8672906395709053200918571384832000 < (6165110486645260374752524624663131 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6165110486645260374752524624663131 : Int) * 1099511627776 ≤ (781584668082 : Int) * 8672906395709053200918571384832000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.hi))) = N3.frac (781584668082) 1099511627776 := root129_rup_cert (781584668082 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082F01.g.lo = N3.frac (195396167019) (274877906944) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (781584668076 : Int) * 274877906944 = (195396167019 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.lo))) = q11EdgeS005G018082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082F01.g.hi = N3.frac (390792334041) (549755813888) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (781584668082 : Int) * 549755813888 = (390792334041 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F01AtanValue.hi))) = q11EdgeS005G018082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082F01.l.lo = N3.frac (220776327793) (274877906944) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (220776327793 : Int) * 274877906944 = (220776327793 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.lo) = q11EdgeS005G018082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082F01.l.hi = N3.frac (1766210622347) (2199023255552) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1766210622347 : Int) * 2199023255552 = (1766210622347 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F01LogValue.hi) = q11EdgeS005G018082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082F01.a.lo = N3.frac (304635152257) (274877906944) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (304635152257 : Int) * 274877906944 = (304635152257 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082F01AtanValue.lo = q11EdgeS005G018082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082F01.a.hi = N3.frac (609270304515) (549755813888) := by simp only [q11EdgeS005G018082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (609270304515 : Int) * 549755813888 = (609270304515 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082F01AtanValue.hi = q11EdgeS005G018082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082F01_exact : edge (q11EdgeS005G018082X + frequencyEdge 1) q11EdgeS005G018082Y = q11EdgeS005G018082F01 := by
  rw [q11EdgeS005G018082F01U_exact]
  exact q11EdgeS005G018082F01AtU_exact

end Li2Lean.P0.Q11Data
end
