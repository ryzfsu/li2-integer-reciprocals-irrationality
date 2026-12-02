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

def q11EdgeS005G018082F03U : Rat := ((78840741251702706023109 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082F03LogArgument : Rat := ((6601825777431230343232608086893631666442025881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082F03AtanArgument : Rat := ((26280247083900902007703 : Rat) / 6548649532650000000000)
theorem q11EdgeS005G018082F03U_exact : q11EdgeS005G018082X + frequencyEdge 3 = q11EdgeS005G018082F03U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 2 + (7 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (78840741251702706023109 : Int) * 19719906039674818205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X + frequencyEdge 3) = N3.frac (78840741251702706023109) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082F03U = N3.frac (78840741251702706023109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78840741251702706023109 : Int) * 19719906039674818205000 = (78840741251702706023109 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X + frequencyEdge 3) = q11EdgeS005G018082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082F03LogArgument_exact : q11EdgeS005G018082F03U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082F03LogArgument := by
  have hBridge1 : q11EdgeS005G018082F03U = N3.frac (78840741251702706023109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78840741251702706023109 : Int) * (78840741251702706023109 : Int) * (388874694213603372713468659599799422025000000 : Int) = (6215862481117936772488405586893631666442025881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03U * q11EdgeS005G018082F03U) = N3.frac (6215862481117936772488405586893631666442025881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03U ^ 2) = (q11EdgeS005G018082F03U * q11EdgeS005G018082F03U) := pow_two q11EdgeS005G018082F03U
  have hBridge8 : (q11EdgeS005G018082F03U ^ 2) = N3.frac (6215862481117936772488405586893631666442025881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6215862481117936772488405586893631666442025881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (6601825777431230343232608086893631666442025881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082F03U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (6601825777431230343232608086893631666442025881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082F03LogArgument = N3.frac (6601825777431230343232608086893631666442025881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6601825777431230343232608086893631666442025881 : Int) * 388874694213603372713468659599799422025000000 = (6601825777431230343232608086893631666442025881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082F03U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082F03AtanArgument_exact : q11EdgeS005G018082F03U / q11EdgeS005G018082Y = q11EdgeS005G018082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G018082F03U = N3.frac (78840741251702706023109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78840741251702706023109 : Int) * 3943981207934963641 * (6548649532650000000000 : Int) = (26280247083900902007703 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03U / q11EdgeS005G018082Y) = N3.frac (26280247083900902007703) (6548649532650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082F03AtanArgument = N3.frac (26280247083900902007703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26280247083900902007703 : Int) * 6548649532650000000000 = (26280247083900902007703 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F03U / q11EdgeS005G018082Y) = q11EdgeS005G018082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082F03LogK : Int := 4
def q11EdgeS005G018082F03LogDown : Rat := ((1166632901749 : Rat) / 1099511627776)
def q11EdgeS005G018082F03LogUp : Rat := ((583316450875 : Rat) / 549755813888)
def q11EdgeS005G018082F03LogY : Rat := ((67121273973 : Rat) / 2266144529525)
theorem q11EdgeS005G018082F03LogK_exact : logRed q11EdgeS005G018082F03LogArgument = q11EdgeS005G018082F03LogK := by
  have hBridge1 : q11EdgeS005G018082F03LogArgument = N3.frac (6601825777431230343232608086893631666442025881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (29480054943097608467720355070878152228836521 : Int) * 6601825777431230343232608086893631666442025881 + (-500475319015043796908562299326596181906248752 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082F03LogArgument.num = (6601825777431230343232608086893631666442025881 : Int) ∧ q11EdgeS005G018082F03LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (29480054943097608467720355070878152228836521) (-500475319015043796908562299326596181906248752) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 6601825777431230343232608086893631666442025881 := by decide +kernel
  have hInt6 : (6601825777431230343232608086893631666442025881 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6601825777431230343232608086893631666442025881 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6221995107417653963415498553596790752400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6601825777431230343232608086893631666442025881 : Int) * 1 * (6221995107417653963415498553596790752400000000 : Int) = (6601825777431230343232608086893631666442025881 : Int) * 388874694213603372713468659599799422025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F03LogArgument / pow2z (4 : Int)) = N3.frac (6601825777431230343232608086893631666442025881) (6221995107417653963415498553596790752400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6221995107417653963415498553596790752400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6601825777431230343232608086893631666442025881 : Int) * 3 ≤ (4 : Int) * 6221995107417653963415498553596790752400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6221995107417653963415498553596790752400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6221995107417653963415498553596790752400000000 ≤ (6601825777431230343232608086893631666442025881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6601825777431230343232608086893631666442025881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G018082F03LogDown_exact : rdn (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK) = q11EdgeS005G018082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogArgument = N3.frac (6601825777431230343232608086893631666442025881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6221995107417653963415498553596790752400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6601825777431230343232608086893631666442025881 : Int) * 1 * (6221995107417653963415498553596790752400000000 : Int) = (6601825777431230343232608086893631666442025881 : Int) * 388874694213603372713468659599799422025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK) = N3.frac (6601825777431230343232608086893631666442025881) (6221995107417653963415498553596790752400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6221995107417653963415498553596790752400000000 : Nat) := by decide +kernel
  have hInt17 : (1166632901749 : Int) * 6221995107417653963415498553596790752400000000 ≤ (6601825777431230343232608086893631666442025881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6601825777431230343232608086893631666442025881 : Int) * 1099511627776 < ((1166632901749 : Int)+1) * 6221995107417653963415498553596790752400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK)) = N3.frac (1166632901749) 1099511627776 := root129_rdn_cert (1166632901749 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F03LogDown = N3.frac (1166632901749) (1099511627776) := by simp only [q11EdgeS005G018082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1166632901749 : Int) * 1099511627776 = (1166632901749 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK)) = q11EdgeS005G018082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F03LogUp_exact : rup (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK) = q11EdgeS005G018082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogArgument = N3.frac (6601825777431230343232608086893631666442025881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6221995107417653963415498553596790752400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6601825777431230343232608086893631666442025881 : Int) * 1 * (6221995107417653963415498553596790752400000000 : Int) = (6601825777431230343232608086893631666442025881 : Int) * 388874694213603372713468659599799422025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK) = N3.frac (6601825777431230343232608086893631666442025881) (6221995107417653963415498553596790752400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6221995107417653963415498553596790752400000000 : Nat) := by decide +kernel
  have hInt17 : ((1166632901750 : Int)-1) * 6221995107417653963415498553596790752400000000 < (6601825777431230343232608086893631666442025881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6601825777431230343232608086893631666442025881 : Int) * 1099511627776 ≤ (1166632901750 : Int) * 6221995107417653963415498553596790752400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK)) = N3.frac (1166632901750) 1099511627776 := root129_rup_cert (1166632901750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F03LogUp = N3.frac (583316450875) (549755813888) := by simp only [q11EdgeS005G018082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1166632901750 : Int) * 549755813888 = (583316450875 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082F03LogArgument / pow2z q11EdgeS005G018082F03LogK)) = q11EdgeS005G018082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F03LogY_exact : logCoordinate q11EdgeS005G018082F03LogDown = q11EdgeS005G018082F03LogY := by
  have hBridge1 : q11EdgeS005G018082F03LogDown = N3.frac (1166632901749) (1099511627776) := by simp only [q11EdgeS005G018082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1166632901749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (67121273973 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082F03LogDown - (1 : Rat)) = N3.frac (67121273973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1166632901749 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2266144529525 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F03LogDown + (1 : Rat)) = N3.frac (2266144529525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67121273973 : Int) * 1099511627776 * (2266144529525 : Int) = (67121273973 : Int) * 1099511627776 * (2266144529525 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082F03LogDown - (1 : Rat)) / (q11EdgeS005G018082F03LogDown + (1 : Rat))) = N3.frac (67121273973) (2266144529525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082F03LogDown = ((q11EdgeS005G018082F03LogDown - (1 : Rat)) / (q11EdgeS005G018082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082F03LogDown = N3.frac (67121273973) (2266144529525) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67121273973 : Int) * 2266144529525 = (67121273973 : Int) * 2266144529525 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082F03LogDown = q11EdgeS005G018082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082F03LogH0 : Rat := ((275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668 : Rat) / 275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125)
def q11EdgeS005G018082F03LogH1 : Rat := ((53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101 : Rat) / 160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375)
def q11EdgeS005G018082F03LogH2 : Rat := ((2086981480957689672240196036499798621948416744338212789470753054530074158048 : Rat) / 10428368124719175505902706839643669462510916735353106940067869825985595703125)
def q11EdgeS005G018082F03LogH3 : Rat := ((290294997519739781315469788250458769525011918014087 : Rat) / 2030678375391309300776649607309192155212057936328125)
def q11EdgeS005G018082F03LogH4 : Rat := ((56530068704434746308824436 : Rat) / 508405691840912276075836875)
def q11EdgeS005G018082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F03LogP1 : Rat := ((4505265419758527204729 : Rat) / 5135411028696083596725625)
def q11EdgeS005G018082F03LogP2 : Rat := ((20297416502471978331247957453215990279963441 : Rat) / 26372446433653367542553891004015482535221531640625)
def q11EdgeS005G018082F03LogP3 : Rat := ((91445248679023074595129095270609482547338066220093082038042312489 : Rat) / 135433352269080201375359829086281421591050866692897492728154153584228515625)
def q11EdgeS005G018082F03LogP4 : Rat := ((411985116674821797542740191274567874808520364868510859256825577327990231622708296560481 : Rat) / 695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625)
def q11EdgeS005G018082F03LogP5 : Rat := ((1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649 : Rat) / 3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625)
def q11EdgeS005G018082F03LogP6 : Rat := ((8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121 : Rat) / 18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625)
theorem q11EdgeS005G018082F03LogH6_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 6 0 = q11EdgeS005G018082F03LogH6 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082F03LogH5_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 5 1 = q11EdgeS005G018082F03LogH5 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4505265419758527204729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5135411028696083596725625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH6)) = q11EdgeS005G018082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 5 0 q11EdgeS005G018082F03LogH6 q11EdgeS005G018082F03LogH5 q11EdgeS005G018082F03LogH6_exact hBridge32
theorem q11EdgeS005G018082F03LogH4_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 4 2 = q11EdgeS005G018082F03LogH4 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH4 = N3.frac (56530068704434746308824436) (508405691840912276075836875) := by simp only [q11EdgeS005G018082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56489521315656919563981875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4505265419758527204729 : Int) * (1 : Int) * (56489521315656919563981875 : Int) = (4505265419758527204729 : Int) * 5135411028696083596725625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH5) = N3.frac (4505265419758527204729) (56489521315656919563981875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56489521315656919563981875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (508405691840912276075836875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56489521315656919563981875 + (4505265419758527204729 : Int) * 9) * (508405691840912276075836875 : Int) = (56530068704434746308824436 : Int) * 9 * 56489521315656919563981875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH5)) = N3.frac (56530068704434746308824436) (508405691840912276075836875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (508405691840912276075836875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (508405691840912276075836875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56530068704434746308824436 : Int) * 508405691840912276075836875 = (56530068704434746308824436 : Int) * 508405691840912276075836875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH5)) = q11EdgeS005G018082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 4 1 q11EdgeS005G018082F03LogH5 q11EdgeS005G018082F03LogH4 q11EdgeS005G018082F03LogH5_exact hBridge32
theorem q11EdgeS005G018082F03LogH3_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 3 3 = q11EdgeS005G018082F03LogH3 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH3 = N3.frac (290294997519739781315469788250458769525011918014087) (2030678375391309300776649607309192155212057936328125) := by simp only [q11EdgeS005G018082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F03LogH4 = N3.frac (56530068704434746308824436) (508405691840912276075836875) := by simp only [q11EdgeS005G018082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (508405691840912276075836875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (290096910770187042968092801044170307887436848046875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4505265419758527204729 : Int) * (56530068704434746308824436 : Int) * (290096910770187042968092801044170307887436848046875 : Int) = (28298107078962621053855315184065948225009995316 : Int) * 5135411028696083596725625 * 508405691840912276075836875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH4) = N3.frac (28298107078962621053855315184065948225009995316) (290096910770187042968092801044170307887436848046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (290096910770187042968092801044170307887436848046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2030678375391309300776649607309192155212057936328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 290096910770187042968092801044170307887436848046875 + (28298107078962621053855315184065948225009995316 : Int) * 7) * (2030678375391309300776649607309192155212057936328125 : Int) = (290294997519739781315469788250458769525011918014087 : Int) * 7 * 290096910770187042968092801044170307887436848046875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH4)) = N3.frac (290294997519739781315469788250458769525011918014087) (2030678375391309300776649607309192155212057936328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2030678375391309300776649607309192155212057936328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2030678375391309300776649607309192155212057936328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (290294997519739781315469788250458769525011918014087 : Int) * 2030678375391309300776649607309192155212057936328125 = (290294997519739781315469788250458769525011918014087 : Int) * 2030678375391309300776649607309192155212057936328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH4)) = q11EdgeS005G018082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 3 2 q11EdgeS005G018082F03LogH4 q11EdgeS005G018082F03LogH3 q11EdgeS005G018082F03LogH4_exact hBridge32
theorem q11EdgeS005G018082F03LogH2_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 2 4 = q11EdgeS005G018082F03LogH2 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH2 = N3.frac (2086981480957689672240196036499798621948416744338212789470753054530074158048) (10428368124719175505902706839643669462510916735353106940067869825985595703125) := by simp only [q11EdgeS005G018082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F03LogH3 = N3.frac (290294997519739781315469788250458769525011918014087) (2030678375391309300776649607309192155212057936328125) := by simp only [q11EdgeS005G018082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2030678375391309300776649607309192155212057936328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4505265419758527204729 : Int) * (290294997519739781315469788250458769525011918014087 : Int) * (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) = (1307856013854571059654668571064729446233397267591401457179089332955017423 : Int) * 5135411028696083596725625 * 2030678375391309300776649607309192155212057936328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH3) = N3.frac (1307856013854571059654668571064729446233397267591401457179089332955017423) (10428368124719175505902706839643669462510916735353106940067869825985595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10428368124719175505902706839643669462510916735353106940067869825985595703125 + (1307856013854571059654668571064729446233397267591401457179089332955017423 : Int) * 5) * (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) = (2086981480957689672240196036499798621948416744338212789470753054530074158048 : Int) * 5 * 10428368124719175505902706839643669462510916735353106940067869825985595703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH3)) = N3.frac (2086981480957689672240196036499798621948416744338212789470753054530074158048) (10428368124719175505902706839643669462510916735353106940067869825985595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2086981480957689672240196036499798621948416744338212789470753054530074158048 : Int) * 10428368124719175505902706839643669462510916735353106940067869825985595703125 = (2086981480957689672240196036499798621948416744338212789470753054530074158048 : Int) * 10428368124719175505902706839643669462510916735353106940067869825985595703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH3)) = q11EdgeS005G018082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 2 3 q11EdgeS005G018082F03LogH3 q11EdgeS005G018082F03LogH2 q11EdgeS005G018082F03LogH3_exact hBridge32
theorem q11EdgeS005G018082F03LogH1_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 1 5 = q11EdgeS005G018082F03LogH1 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH1 = N3.frac (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101) (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375) := by simp only [q11EdgeS005G018082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F03LogH2 = N3.frac (2086981480957689672240196036499798621948416744338212789470753054530074158048) (10428368124719175505902706839643669462510916735353106940067869825985595703125) := by simp only [q11EdgeS005G018082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10428368124719175505902706839643669462510916735353106940067869825985595703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53553956678985549288313624596160354877709006821738526618223528737540466678896234806214196319580078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4505265419758527204729 : Int) * (2086981480957689672240196036499798621948416744338212789470753054530074158048 : Int) * (53553956678985549288313624596160354877709006821738526618223528737540466678896234806214196319580078125 : Int) = (9402405497835118511549224554025592618969233465945452901376154232639812477510530603881227599008992 : Int) * 5135411028696083596725625 * 10428368124719175505902706839643669462510916735353106940067869825985595703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH2) = N3.frac (9402405497835118511549224554025592618969233465945452901376154232639812477510530603881227599008992) (53553956678985549288313624596160354877709006821738526618223528737540466678896234806214196319580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53553956678985549288313624596160354877709006821738526618223528737540466678896234806214196319580078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53553956678985549288313624596160354877709006821738526618223528737540466678896234806214196319580078125 + (9402405497835118511549224554025592618969233465945452901376154232639812477510530603881227599008992 : Int) * 3) * (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 : Int) = (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101 : Int) * 3 * 53553956678985549288313624596160354877709006821738526618223528737540466678896234806214196319580078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH2)) = N3.frac (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101) (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101 : Int) * 160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 = (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101 : Int) * 160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH2)) = q11EdgeS005G018082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 1 4 q11EdgeS005G018082F03LogH2 q11EdgeS005G018082F03LogH1 q11EdgeS005G018082F03LogH2_exact hBridge32
theorem q11EdgeS005G018082F03LogH0_exact : hsum (q11EdgeS005G018082F03LogY ^ 2) 0 6 = q11EdgeS005G018082F03LogH0 := by
  have hBridge1 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge8 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F03LogH0 = N3.frac (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668) (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125) := by simp only [q11EdgeS005G018082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F03LogH1 = N3.frac (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101) (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375) := by simp only [q11EdgeS005G018082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4505265419758527204729 : Int) * (53582163895479054643848272269822431655565914522136362976927657200238386116328766398025840002377105101 : Int) * (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) = (80467290038045214776236618393164438402912188905522974326490237350391940154271085247073356076867937216593032855536192407543 : Int) * 5135411028696083596725625 * 160661870036956647864940873788481064633127020465215579854670586212621400036688704418642588958740234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH1) = N3.frac (80467290038045214776236618393164438402912188905522974326490237350391940154271085247073356076867937216593032855536192407543) (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 + (80467290038045214776236618393164438402912188905522974326490237350391940154271085247073356076867937216593032855536192407543 : Int) * 1) * (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) = (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668 : Int) * 1 * 275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH1)) = N3.frac (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668) (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668 : Int) * 275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 = (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668 : Int) * 275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F03LogY ^ 2) * q11EdgeS005G018082F03LogH1)) = q11EdgeS005G018082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 0 5 q11EdgeS005G018082F03LogH1 q11EdgeS005G018082F03LogH0 q11EdgeS005G018082F03LogH1_exact hBridge32
theorem q11EdgeS005G018082F03LogP0_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F03LogP0 := by
  have hBridge1 : q11EdgeS005G018082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082F03LogP1_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F03LogP1 := by
  have hBridge1 : q11EdgeS005G018082F03LogP1 = N3.frac (4505265419758527204729) (5135411028696083596725625) := by simp only [q11EdgeS005G018082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge10 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4505265419758527204729 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 1 * 5135411028696083596725625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogP0 * (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4505265419758527204729 : Int) * 5135411028696083596725625 = (4505265419758527204729 : Int) * 5135411028696083596725625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F03LogP0 * (q11EdgeS005G018082F03LogY ^ 2)) = q11EdgeS005G018082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 0 q11EdgeS005G018082F03LogP0 q11EdgeS005G018082F03LogP1 q11EdgeS005G018082F03LogP0_exact hBridge19
theorem q11EdgeS005G018082F03LogP2_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F03LogP2 := by
  have hBridge1 : q11EdgeS005G018082F03LogP2 = N3.frac (20297416502471978331247957453215990279963441) (26372446433653367542553891004015482535221531640625) := by simp only [q11EdgeS005G018082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F03LogP1 = N3.frac (4505265419758527204729) (5135411028696083596725625) := by simp only [q11EdgeS005G018082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge10 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge9.trans hBridge8
  have hInt11 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26372446433653367542553891004015482535221531640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4505265419758527204729 : Int) * (4505265419758527204729 : Int) * (26372446433653367542553891004015482535221531640625 : Int) = (20297416502471978331247957453215990279963441 : Int) * 5135411028696083596725625 * 5135411028696083596725625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogP1 * (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (20297416502471978331247957453215990279963441) (26372446433653367542553891004015482535221531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26372446433653367542553891004015482535221531640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26372446433653367542553891004015482535221531640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20297416502471978331247957453215990279963441 : Int) * 26372446433653367542553891004015482535221531640625 = (20297416502471978331247957453215990279963441 : Int) * 26372446433653367542553891004015482535221531640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F03LogP1 * (q11EdgeS005G018082F03LogY ^ 2)) = q11EdgeS005G018082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 1 q11EdgeS005G018082F03LogP1 q11EdgeS005G018082F03LogP2 q11EdgeS005G018082F03LogP1_exact hBridge19
theorem q11EdgeS005G018082F03LogP3_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F03LogP3 := by
  have hBridge1 : q11EdgeS005G018082F03LogP3 = N3.frac (91445248679023074595129095270609482547338066220093082038042312489) (135433352269080201375359829086281421591050866692897492728154153584228515625) := by simp only [q11EdgeS005G018082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F03LogP2 = N3.frac (20297416502471978331247957453215990279963441) (26372446433653367542553891004015482535221531640625) := by simp only [q11EdgeS005G018082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge10 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge9.trans hBridge8
  have hInt11 : (26372446433653367542553891004015482535221531640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (135433352269080201375359829086281421591050866692897492728154153584228515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20297416502471978331247957453215990279963441 : Int) * (4505265419758527204729 : Int) * (135433352269080201375359829086281421591050866692897492728154153584228515625 : Int) = (91445248679023074595129095270609482547338066220093082038042312489 : Int) * 26372446433653367542553891004015482535221531640625 * 5135411028696083596725625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogP2 * (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (91445248679023074595129095270609482547338066220093082038042312489) (135433352269080201375359829086281421591050866692897492728154153584228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135433352269080201375359829086281421591050866692897492728154153584228515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (135433352269080201375359829086281421591050866692897492728154153584228515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91445248679023074595129095270609482547338066220093082038042312489 : Int) * 135433352269080201375359829086281421591050866692897492728154153584228515625 = (91445248679023074595129095270609482547338066220093082038042312489 : Int) * 135433352269080201375359829086281421591050866692897492728154153584228515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F03LogP2 * (q11EdgeS005G018082F03LogY ^ 2)) = q11EdgeS005G018082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 2 q11EdgeS005G018082F03LogP2 q11EdgeS005G018082F03LogP3 q11EdgeS005G018082F03LogP2_exact hBridge19
theorem q11EdgeS005G018082F03LogP4_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F03LogP4 := by
  have hBridge1 : q11EdgeS005G018082F03LogP4 = N3.frac (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481) (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625) := by simp only [q11EdgeS005G018082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F03LogP3 = N3.frac (91445248679023074595129095270609482547338066220093082038042312489) (135433352269080201375359829086281421591050866692897492728154153584228515625) := by simp only [q11EdgeS005G018082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge10 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge9.trans hBridge8
  have hInt11 : (135433352269080201375359829086281421591050866692897492728154153584228515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91445248679023074595129095270609482547338066220093082038042312489 : Int) * (4505265419758527204729 : Int) * (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 : Int) = (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481 : Int) * 135433352269080201375359829086281421591050866692897492728154153584228515625 * 5135411028696083596725625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogP3 * (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481) (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481 : Int) * 695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 = (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481 : Int) * 695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F03LogP3 * (q11EdgeS005G018082F03LogY ^ 2)) = q11EdgeS005G018082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 3 q11EdgeS005G018082F03LogP3 q11EdgeS005G018082F03LogP4 q11EdgeS005G018082F03LogP3_exact hBridge19
theorem q11EdgeS005G018082F03LogP5_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F03LogP5 := by
  have hBridge1 : q11EdgeS005G018082F03LogP5 = N3.frac (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649) (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625) := by simp only [q11EdgeS005G018082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F03LogP4 = N3.frac (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481) (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625) := by simp only [q11EdgeS005G018082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge10 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge9.trans hBridge8
  have hInt11 : (695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (411985116674821797542740191274567874808520364868510859256825577327990231622708296560481 : Int) * (4505265419758527204729 : Int) * (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 : Int) = (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649 : Int) * 695505930895916224523553566183900712697519569113487358678227645942083982842808244236548004150390625 * 5135411028696083596725625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogP4 * (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649) (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649 : Int) * 3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 = (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649 : Int) * 3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F03LogP4 * (q11EdgeS005G018082F03LogY ^ 2)) = q11EdgeS005G018082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 4 q11EdgeS005G018082F03LogP4 q11EdgeS005G018082F03LogP5 q11EdgeS005G018082F03LogP4_exact hBridge19
theorem q11EdgeS005G018082F03LogP6_exact : (q11EdgeS005G018082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F03LogP6 := by
  have hBridge1 : q11EdgeS005G018082F03LogP6 = N3.frac (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121) (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625) := by simp only [q11EdgeS005G018082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F03LogP5 = N3.frac (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649) (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625) := by simp only [q11EdgeS005G018082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge10 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge9.trans hBridge8
  have hInt11 : (3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1856102299610256831398030063595050058737728812225253424711935028955366650784100010822521877257117818017714649 : Int) * (4505265419758527204729 : Int) * (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 : Int) = (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121 : Int) * 3571708828046424369504414387916979359511718785334856401894786206532714306127989810039635016602241127712584476566314697265625 * 5135411028696083596725625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F03LogP5 * (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121) (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121 : Int) * 18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 = (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121 : Int) * 18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F03LogP5 * (q11EdgeS005G018082F03LogY ^ 2)) = q11EdgeS005G018082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03LogY ^ 2) 5 q11EdgeS005G018082F03LogP5 q11EdgeS005G018082F03LogP6 q11EdgeS005G018082F03LogP5_exact hBridge19
def q11EdgeS005G018082F03LogPositive : QI := ⟨((3113645795077 : Rat) / 1099511627776), ((3113645795079 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F03LogPositive_exact : logPos q11EdgeS005G018082F03LogArgument q11EdgeS005G018082F03LogK = q11EdgeS005G018082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082F03LogArgument q11EdgeS005G018082F03LogK q11EdgeS005G018082F03LogDown q11EdgeS005G018082F03LogUp q11EdgeS005G018082F03LogY q11EdgeS005G018082F03LogH0 q11EdgeS005G018082F03LogP6 q11EdgeS005G018082F03LogPositive
    q11EdgeS005G018082F03LogDown_exact q11EdgeS005G018082F03LogUp_exact q11EdgeS005G018082F03LogY_exact q11EdgeS005G018082F03LogH0_exact q11EdgeS005G018082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F03LogDown = N3.frac (1166632901749) (1099511627776) := by simp only [q11EdgeS005G018082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F03LogUp = N3.frac (583316450875) (549755813888) := by simp only [q11EdgeS005G018082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F03LogY = N3.frac (67121273973) (2266144529525) := by simp only [q11EdgeS005G018082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082F03LogH0 = N3.frac (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668) (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125) := by simp only [q11EdgeS005G018082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F03LogP6 = N3.frac (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121) (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625) := by simp only [q11EdgeS005G018082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1166632901749 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2266144529525 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2266144529525 ≤ (67121273973 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67121273973 : Int) * (275102047049612721666616144488000575120805258659689465920225028140369393512009486458298969634449434771085597728461767881860668 : Int) * (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) = (18465199870550191814531135402004040413665137338876147413133470675621368763343437406342518580377488170285028943766548781854301793840793964 : Int) * 2266144529525 * 275021579759574676451839907869607410682402346470783942945898537903019001571855215373051896278372566833869004695606231689453125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0) = N3.frac (18465199870550191814531135402004040413665137338876147413133470675621368763343437406342518580377488170285028943766548781854301793840793964) (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (18465199870550191814531135402004040413665137338876147413133470675621368763343437406342518580377488170285028943766548781854301793840793964 : Int) * (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) = (36930399741100383629062270804008080827330274677752294826266941351242737526686874812685037160754976340570057887533097563708603587681587928 : Int) * 1 * 623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) = N3.frac (36930399741100383629062270804008080827330274677752294826266941351242737526686874812685037160754976340570057887533097563708603587681587928) (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (41566060115329471901080023654271348391365508281717519350915626116319673213224017697140234138675619348442953426660591893803669057275776227287264168262481689453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67121273973 : Int) * (8362233505968371369220495250695274234540867833973535390933267725077755395801628956318803637264641644798236153669419735510725375121 : Int) * (41566060115329471901080023654271348391365508281717519350915626116319673213224017697140234138675619348442953426660591893803669057275776227287264168262481689453125 : Int) = (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * 2266144529525 * 18342192906840771330604138490808577939421887977702338403069215032713535863382441556914683582961980827564380600099532344854874248061239719390869140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) = N3.frac (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733) (41566060115329471901080023654271348391365508281717519350915626116319673213224017697140234138675619348442953426660591893803669057275776227287264168262481689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2266144529525 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (67121273973 : Int) * (67121273973 : Int) * (5135411028696083596725625 : Int) = (4505265419758527204729 : Int) * 2266144529525 * 2266144529525 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) = N3.frac (4505265419758527204729) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082F03LogY ^ 2) = (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogY) := pow_two q11EdgeS005G018082F03LogY
  have hBridge38 : (q11EdgeS005G018082F03LogY ^ 2) = N3.frac (4505265419758527204729) (5135411028696083596725625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5135411028696083596725625 - (4505265419758527204729 : Int) * 1) * (5135411028696083596725625 : Int) = (5130905763276325069520896 : Int) * 1 * 5135411028696083596725625 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2)) = N3.frac (5130905763276325069520896) (5135411028696083596725625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (41566060115329471901080023654271348391365508281717519350915626116319673213224017697140234138675619348442953426660591893803669057275776227287264168262481689453125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5135411028696083596725625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (41529594459079801428981813335290824198517550376912648228045513534955522690838951134284547154466645418164486553904039179418506271253006909440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5130905763276325069520896 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * 5135411028696083596725625 * (41529594459079801428981813335290824198517550376912648228045513534955522690838951134284547154466645418164486553904039179418506271253006909440000000000000000000000 : Int) = (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * 41566060115329471901080023654271348391365508281717519350915626116319673213224017697140234138675619348442953426660591893803669057275776227287264168262481689453125 * (5130905763276325069520896 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))) = N3.frac (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733) (41529594459079801428981813335290824198517550376912648228045513534955522690838951134284547154466645418164486553904039179418506271253006909440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (41529594459079801428981813335290824198517550376912648228045513534955522690838951134284547154466645418164486553904039179418506271253006909440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * (20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 : Int) = (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * 1 * 41529594459079801428981813335290824198517550376912648228045513534955522690838951134284547154466645418164486553904039179418506271253006909440000000000000000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2)))) = N3.frac (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733) (20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G018082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G018082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G018082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((583316450875 : Int) * 1099511627776 - (1166632901749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082F03LogUp - q11EdgeS005G018082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1166632901749 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166632901749 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1166632901749 : Int) = (1 : Int) * 1099511627776 * (1166632901749 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082F03LogUp - q11EdgeS005G018082F03LogDown) / q11EdgeS005G018082F03LogDown) = N3.frac (1) (1166632901749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((36930399741100383629062270804008080827330274677752294826266941351242737526686874812685037160754976340570057887533097563708603587681587928 : Int) * 20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 - (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * 623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625) * (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 : Int) = (1933534702772555729727783701103595019268204296860942362651431227402020298152416296683336739333444463396320414515705456381306705967629228299416985155003471912047 : Int) * 623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 * 20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) = N3.frac (1933534702772555729727783701103595019268204296860942362651431227402020298152416296683336739333444463396320414515705456381306705967629228299416985155003471912047) (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1933534702772555729727783701103595019268204296860942362651431227402020298152416296683336739333444463396320414515705456381306705967629228299416985155003471912047 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000) * (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 : Int) = (92404201674258271479132785343898756281013042297898885232701947353127966627516412446615073059585192760222623336210864530081887912580816044844355247834493951958127 : Int) * 32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogK : Rat) * L2.lo)) = N3.frac (92404201674258271479132785343898756281013042297898885232701947353127966627516412446615073059585192760222623336210864530081887912580816044844355247834493951958127) (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((36930399741100383629062270804008080827330274677752294826266941351242737526686874812685037160754976340570057887533097563708603587681587928 : Int) * 20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 + (561283766180303385346058001168662820632985449749320746206243523135102462649480191136764468468428924146167759177598851339148594983459839025733 : Int) * 623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625) * (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) = (2706948583881578024088545752738367922498141220747435718497139697259839700720854317151122270724535089756612241583074905176967528736115865511437597144228152390091 : Int) * 623238648473483617782058844339790830727326124639790722545057684704622375394187072522982236855161698900404694481404599746553897857666015625 * 20764797229539900714490906667645412099258775188456324114022756767477761345419475567142273577233322709082243276952019589709253135626503454720000000000000000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) = N3.frac (2706948583881578024088545752738367922498141220747435718497139697259839700720854317151122270724535089756612241583074905176967528736115865511437597144228152390091) (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1166632901749 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2706948583881578024088545752738367922498141220747435718497139697259839700720854317151122270724535089756612241583074905176967528736115865511437597144228152390091 : Int) * 1166632901749 + (1 : Int) * 45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000) * (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) = (2706948583920735632138602565890414833283778981909742097086094334917296818230191295763753948310706539037443808366256251173219022200697993127437597144228152390091 : Int) * 45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 * 1166632901749 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogUp - q11EdgeS005G018082F03LogDown) / q11EdgeS005G018082F03LogDown)) = N3.frac (2706948583920735632138602565890414833283778981909742097086094334917296818230191295763753948310706539037443808366256251173219022200697993127437597144228152390091) (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2706948583920735632138602565890414833283778981909742097086094334917296818230191295763753948310706539037443808366256251173219022200697993127437597144228152390091 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000) * (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Int) = (129365882344000737681488335081423591726014072162038141741630294132592037331543186165221989096502845539585119906219132194193956452296337308679792592489028054856139 : Int) * 45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogUp - q11EdgeS005G018082F03LogDown) / q11EdgeS005G018082F03LogDown)) + ((q11EdgeS005G018082F03LogK : Rat) * L2.hi)) = N3.frac (129365882344000737681488335081423591726014072162038141741630294132592037331543186165221989096502845539585119906219132194193956452296337308679792592489028054856139) (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3113645795077 : Int) * 32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 ≤ (92404201674258271479132785343898756281013042297898885232701947353127966627516412446615073059585192760222623336210864530081887912580816044844355247834493951958127 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (92404201674258271479132785343898756281013042297898885232701947353127966627516412446615073059585192760222623336210864530081887912580816044844355247834493951958127 : Int) * 1099511627776 < ((3113645795077 : Int)+1) * 32630395646419843979914281906299933298835218153288509322035760634607910685659175891223572764223792828557810863781745069543112070270219714560000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogK : Rat) * L2.lo))) = N3.frac (3113645795077) 1099511627776 := root129_rdn_cert (3113645795077 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3113645795079 : Int)-1) * 45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 < (129365882344000737681488335081423591726014072162038141741630294132592037331543186165221989096502845539585119906219132194193956452296337308679792592489028054856139 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (129365882344000737681488335081423591726014072162038141741630294132592037331543186165221989096502845539585119906219132194193956452296337308679792592489028054856139 : Int) * 1099511627776 ≤ (3113645795079 : Int) * 45682553904987781571879994668819906618369305414603913050850064888451074959922846247713001869913309959980935209294443097360356898378307600384000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogUp - q11EdgeS005G018082F03LogDown) / q11EdgeS005G018082F03LogDown)) + ((q11EdgeS005G018082F03LogK : Rat) * L2.hi))) = N3.frac (3113645795079) 1099511627776 := root129_rup_cert (3113645795079 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082F03LogPositive.lo = N3.frac (3113645795077) (1099511627776) := by simp only [q11EdgeS005G018082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082F03LogPositive.hi = N3.frac (3113645795079) (1099511627776) := by simp only [q11EdgeS005G018082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3113645795077 : Int) * 1099511627776 = (3113645795077 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogK : Rat) * L2.lo))) = q11EdgeS005G018082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3113645795079 : Int) * 1099511627776 = (3113645795079 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F03LogY * q11EdgeS005G018082F03LogP6) / ((1 : Rat) - (q11EdgeS005G018082F03LogY ^ 2))))) + ((q11EdgeS005G018082F03LogUp - q11EdgeS005G018082F03LogDown) / q11EdgeS005G018082F03LogDown)) + ((q11EdgeS005G018082F03LogK : Rat) * L2.hi))) = q11EdgeS005G018082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082F03LogValue : QI := ⟨((3113645795077 : Rat) / 1099511627776), ((3113645795079 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F03LogValue_exact : logI q11EdgeS005G018082F03LogArgument = q11EdgeS005G018082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082F03LogArgument q11EdgeS005G018082F03LogK q11EdgeS005G018082F03LogPositive q11EdgeS005G018082F03LogValue q11EdgeS005G018082F03LogK_exact q11EdgeS005G018082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F03LogArgument = N3.frac (6601825777431230343232608086893631666442025881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (6601825777431230343232608086893631666442025881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F03LogPositive.lo = N3.frac (3113645795077) (1099511627776) := by simp only [q11EdgeS005G018082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082F03LogPositive.hi = N3.frac (3113645795079) (1099511627776) := by simp only [q11EdgeS005G018082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082F03LogValue.lo = N3.frac (3113645795077) (1099511627776) := by simp only [q11EdgeS005G018082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082F03LogValue.hi = N3.frac (3113645795079) (1099511627776) := by simp only [q11EdgeS005G018082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3113645795077 : Int) * 1099511627776 = (3113645795077 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F03LogPositive.lo = q11EdgeS005G018082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3113645795079 : Int) * 1099511627776 = (3113645795079 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082F03LogPositive.hi = q11EdgeS005G018082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082F03AtanMagnitude : Rat := ((26280247083900902007703 : Rat) / 6548649532650000000000)
def q11EdgeS005G018082F03AtanReduced : Rat := ((6548649532650000000000 : Rat) / 26280247083900902007703)
def q11EdgeS005G018082F03AtanRatio : Rat := ((-85648953300902007703 : Rat) / 111669637868253608030812)
def q11EdgeS005G018082F03AtanDown : Rat := ((-843309085 : Rat) / 1099511627776)
def q11EdgeS005G018082F03AtanUp : Rat := ((-210827271 : Rat) / 274877906944)
def q11EdgeS005G018082F03AtanIndex : Nat := 1
theorem q11EdgeS005G018082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082F03AtanArgument = q11EdgeS005G018082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082F03AtanArgument = N3.frac (26280247083900902007703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 6548649532650000000000 ≤ (26280247083900902007703 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082F03AtanMagnitude = N3.frac (26280247083900902007703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26280247083900902007703 : Int) * 6548649532650000000000 = (26280247083900902007703 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F03AtanArgument = q11EdgeS005G018082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082F03AtanMagnitude = q11EdgeS005G018082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G018082F03AtanMagnitude = N3.frac (26280247083900902007703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 6548649532650000000000 < (26280247083900902007703 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 6548649532650000000000 * (26280247083900902007703 : Int) = (6548649532650000000000 : Int) * 1 * (26280247083900902007703 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G018082F03AtanMagnitude) = N3.frac (6548649532650000000000) (26280247083900902007703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G018082F03AtanReduced = N3.frac (6548649532650000000000) (26280247083900902007703) := by simp only [q11EdgeS005G018082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (6548649532650000000000 : Int) * 26280247083900902007703 = (6548649532650000000000 : Int) * 26280247083900902007703 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G018082F03AtanMagnitude) = q11EdgeS005G018082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G018082F03AtanIndex_exact : atIdx q11EdgeS005G018082F03AtanReduced = q11EdgeS005G018082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G018082F03AtanReduced = N3.frac (6548649532650000000000) (26280247083900902007703) := by simp only [q11EdgeS005G018082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (26280247083900902007703 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 26280247083900902007703 ≤ (6548649532650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26280247083900902007703 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (6548649532650000000000 : Int) * 8 < (3 : Int) * 26280247083900902007703 := by decide +kernel
  have hBridge25 : q11EdgeS005G018082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G018082F03AtanIndex]
theorem q11EdgeS005G018082F03AtanRatio_exact : (q11EdgeS005G018082F03AtanReduced - (q11EdgeS005G018082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082F03AtanReduced * ((q11EdgeS005G018082F03AtanIndex : Rat) / 4)) = q11EdgeS005G018082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G018082F03AtanReduced = N3.frac (6548649532650000000000) (26280247083900902007703) := by simp only [q11EdgeS005G018082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G018082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G018082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105120988335603608030812 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((6548649532650000000000 : Int) * 4 - (1 : Int) * 26280247083900902007703) * (105120988335603608030812 : Int) = (-85648953300902007703 : Int) * 26280247083900902007703 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082F03AtanReduced - ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-85648953300902007703) (105120988335603608030812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6548649532650000000000 : Int) * (1 : Int) * (26280247083900902007703 : Int) = (1637162383162500000000 : Int) * 26280247083900902007703 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F03AtanReduced * ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1637162383162500000000) (26280247083900902007703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 26280247083900902007703 + (1637162383162500000000 : Int) * 1) * (26280247083900902007703 : Int) = (27917409467063402007703 : Int) * 1 * 26280247083900902007703 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082F03AtanReduced * ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27917409467063402007703) (26280247083900902007703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (105120988335603608030812 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (26280247083900902007703 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111669637868253608030812 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27917409467063402007703 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-85648953300902007703 : Int) * 26280247083900902007703 * (111669637868253608030812 : Int) = (-85648953300902007703 : Int) * 105120988335603608030812 * (27917409467063402007703 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082F03AtanReduced - ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F03AtanReduced * ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-85648953300902007703) (111669637868253608030812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082F03AtanRatio = N3.frac (-85648953300902007703) (111669637868253608030812) := by simp only [q11EdgeS005G018082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (111669637868253608030812 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (111669637868253608030812 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-85648953300902007703 : Int) * 111669637868253608030812 = (-85648953300902007703 : Int) * 111669637868253608030812 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082F03AtanReduced - ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F03AtanReduced * ((q11EdgeS005G018082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082F03AtanDown_exact : rdn q11EdgeS005G018082F03AtanRatio = q11EdgeS005G018082F03AtanDown := by
  have hBridge1 : q11EdgeS005G018082F03AtanRatio = N3.frac (-85648953300902007703) (111669637868253608030812) := by simp only [q11EdgeS005G018082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (111669637868253608030812 : Nat) := by decide +kernel
  have hInt3 : (-843309085 : Int) * 111669637868253608030812 ≤ (-85648953300902007703 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-85648953300902007703 : Int) * 1099511627776 < ((-843309085 : Int)+1) * 111669637868253608030812 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082F03AtanRatio) = N3.frac (-843309085) 1099511627776 := root129_rdn_cert (-843309085 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-843309085 : Int) * 1099511627776 = (-843309085 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082F03AtanRatio) = q11EdgeS005G018082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082F03AtanUp_exact : rup q11EdgeS005G018082F03AtanRatio = q11EdgeS005G018082F03AtanUp := by
  have hBridge1 : q11EdgeS005G018082F03AtanRatio = N3.frac (-85648953300902007703) (111669637868253608030812) := by simp only [q11EdgeS005G018082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (111669637868253608030812 : Nat) := by decide +kernel
  have hInt3 : ((-843309084 : Int)-1) * 111669637868253608030812 < (-85648953300902007703 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-85648953300902007703 : Int) * 1099511627776 ≤ (-843309084 : Int) * 111669637868253608030812 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082F03AtanRatio) = N3.frac (-843309084) 1099511627776 := root129_rup_cert (-843309084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F03AtanUp = N3.frac (-210827271) (274877906944) := by simp only [q11EdgeS005G018082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-843309084 : Int) * 274877906944 = (-210827271 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082F03AtanRatio) = q11EdgeS005G018082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082F03AtanH0 : Rat := ((1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G018082F03AtanH1 : Rat := ((493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G018082F03AtanH2 : Rat := ((1224424501400322647412542409083581580682786774059865125457166859040688040893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G018082F03AtanH3 : Rat := ((144688595894884753527146853424533918763293053970799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G018082F03AtanH4 : Rat := ((13298177615229005329932911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F03AtanP1 : Rat := ((711170212843537225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082F03AtanP2 : Rat := ((505763071635922038977838449960700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082F03AtanP3 : Rat := ((359683631303719841230583520836010537727933264268265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082F03AtanP4 : Rat := ((255796284630602808104423390445739039646946306937293120129606940875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082F03AtanP5 : Rat := ((181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082F03AtanP6 : Rat := ((129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082F03AtanH6_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 6 0 = q11EdgeS005G018082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082F03AtanH5_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 5 1 = q11EdgeS005G018082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-711170212843537225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH6)) = q11EdgeS005G018082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F03AtanDown ^ 2) 5 0 q11EdgeS005G018082F03AtanH6 q11EdgeS005G018082F03AtanH5 q11EdgeS005G018082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfdc3ea0b26f963f : q11EdgeS005G018082F03AtanH4 = N3.frac (13298177615229005329932911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanH4_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 4 2 = q11EdgeS005G018082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH4 = N3.frac (13298177615229005329932911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfdc3ea0b26f963f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-711170212843537225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-711170212843537225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH5) = N3.frac (-711170212843537225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-711170212843537225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298177615229005329932911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH5)) = N3.frac (13298177615229005329932911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298177615229005329932911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298177615229005329932911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH5)) = q11EdgeS005G018082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F03AtanDown ^ 2) 4 1 q11EdgeS005G018082F03AtanH5 q11EdgeS005G018082F03AtanH4 q11EdgeS005G018082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2afc2e9118363753 : q11EdgeS005G018082F03AtanH3 = N3.frac (144688595894884753527146853424533918763293053970799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanH3_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 3 3 = q11EdgeS005G018082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH3 = N3.frac (144688595894884753527146853424533918763293053970799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2afc2e9118363753
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F03AtanH4 = N3.frac (13298177615229005329932911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfdc3ea0b26f963f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-711170212843537225 : Int) * (13298177615229005329932911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9457267805053573992144911157168949181111975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH4) = N3.frac (-9457267805053573992144911157168949181111975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9457267805053573992144911157168949181111975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688595894884753527146853424533918763293053970799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH4)) = N3.frac (144688595894884753527146853424533918763293053970799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688595894884753527146853424533918763293053970799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688595894884753527146853424533918763293053970799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH4)) = q11EdgeS005G018082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F03AtanDown ^ 2) 3 2 q11EdgeS005G018082F03AtanH4 q11EdgeS005G018082F03AtanH3 q11EdgeS005G018082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8706455781a666ed : q11EdgeS005G018082F03AtanH2 = N3.frac (1224424501400322647412542409083581580682786774059865125457166859040688040893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanH2_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 2 4 = q11EdgeS005G018082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH2 = N3.frac (1224424501400322647412542409083581580682786774059865125457166859040688040893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8706455781a666ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F03AtanH3 = N3.frac (144688595894884753527146853424533918763293053970799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2afc2e9118363753
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-711170212843537225 : Int) * (144688595894884753527146853424533918763293053970799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-102898219538597736551786252190157131913294987762504221247691019492775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH3) = N3.frac (-102898219538597736551786252190157131913294987762504221247691019492775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-102898219538597736551786252190157131913294987762504221247691019492775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424501400322647412542409083581580682786774059865125457166859040688040893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH3)) = N3.frac (1224424501400322647412542409083581580682786774059865125457166859040688040893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424501400322647412542409083581580682786774059865125457166859040688040893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424501400322647412542409083581580682786774059865125457166859040688040893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH3)) = q11EdgeS005G018082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F03AtanDown ^ 2) 2 3 q11EdgeS005G018082F03AtanH3 q11EdgeS005G018082F03AtanH2 q11EdgeS005G018082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4df20188013ca36d : q11EdgeS005G018082F03AtanH1 = N3.frac (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanH1_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 1 5 = q11EdgeS005G018082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH1 = N3.frac (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4df20188013ca36d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F03AtanH2 = N3.frac (1224424501400322647412542409083581580682786774059865125457166859040688040893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8706455781a666ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-711170212843537225 : Int) * (1224424501400322647412542409083581580682786774059865125457166859040688040893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-174154846654341880032403163325998178481330354897844388523988112773151123860977526284313548385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH2) = N3.frac (-174154846654341880032403163325998178481330354897844388523988112773151123860977526284313548385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-174154846654341880032403163325998178481330354897844388523988112773151123860977526284313548385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH2)) = N3.frac (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH2)) = q11EdgeS005G018082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F03AtanDown ^ 2) 1 4 q11EdgeS005G018082F03AtanH2 q11EdgeS005G018082F03AtanH1 q11EdgeS005G018082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_331075557e720805 : q11EdgeS005G018082F03AtanH0 = N3.frac (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanH0_exact : hsum (-q11EdgeS005G018082F03AtanDown ^ 2) 0 6 = q11EdgeS005G018082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge8 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (-711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F03AtanH0 = N3.frac (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_331075557e720805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F03AtanH1 = N3.frac (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4df20188013ca36d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-711170212843537225 : Int) * (493412831142883574691369981722003212475046263334031892013378087418819983504204106077777957768800671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-350900508143616804466241013564911615510639007097357194177323711516261355195600158670285946189819472843273561593477975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH1) = N3.frac (-350900508143616804466241013564911615510639007097357194177323711516261355195600158670285946189819472843273561593477975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-350900508143616804466241013564911615510639007097357194177323711516261355195600158670285946189819472843273561593477975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH1)) = N3.frac (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F03AtanDown ^ 2)) * q11EdgeS005G018082F03AtanH1)) = q11EdgeS005G018082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F03AtanDown ^ 2) 0 5 q11EdgeS005G018082F03AtanH1 q11EdgeS005G018082F03AtanH0 q11EdgeS005G018082F03AtanH1_exact hBridge33
theorem q11EdgeS005G018082F03AtanP0_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce9d865bfb6e81c1 : q11EdgeS005G018082F03AtanP1 = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanP1_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP1 = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce9d865bfb6e81c1
  have hBridge2 : q11EdgeS005G018082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge10 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (711170212843537225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F03AtanP0 * (q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711170212843537225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (711170212843537225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F03AtanP0 * (q11EdgeS005G018082F03AtanDown ^ 2)) = q11EdgeS005G018082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03AtanDown ^ 2) 0 q11EdgeS005G018082F03AtanP0 q11EdgeS005G018082F03AtanP1 q11EdgeS005G018082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb16e15a0098555b : q11EdgeS005G018082F03AtanP2 = N3.frac (505763071635922038977838449960700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanP2_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP2 = N3.frac (505763071635922038977838449960700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb16e15a0098555b
  have hBridge2 : q11EdgeS005G018082F03AtanP1 = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce9d865bfb6e81c1
  have hBridge3 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge10 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (711170212843537225 : Int) * (711170212843537225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (505763071635922038977838449960700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F03AtanP1 * (q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (505763071635922038977838449960700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505763071635922038977838449960700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (505763071635922038977838449960700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F03AtanP1 * (q11EdgeS005G018082F03AtanDown ^ 2)) = q11EdgeS005G018082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03AtanDown ^ 2) 1 q11EdgeS005G018082F03AtanP1 q11EdgeS005G018082F03AtanP2 q11EdgeS005G018082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb8e93e211d9bf96 : q11EdgeS005G018082F03AtanP3 = N3.frac (359683631303719841230583520836010537727933264268265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanP3_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP3 = N3.frac (359683631303719841230583520836010537727933264268265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb8e93e211d9bf96
  have hBridge2 : q11EdgeS005G018082F03AtanP2 = N3.frac (505763071635922038977838449960700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb16e15a0098555b
  have hBridge3 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge10 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505763071635922038977838449960700625 : Int) * (711170212843537225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (359683631303719841230583520836010537727933264268265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F03AtanP2 * (q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (359683631303719841230583520836010537727933264268265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359683631303719841230583520836010537727933264268265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (359683631303719841230583520836010537727933264268265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F03AtanP2 * (q11EdgeS005G018082F03AtanDown ^ 2)) = q11EdgeS005G018082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03AtanDown ^ 2) 2 q11EdgeS005G018082F03AtanP2 q11EdgeS005G018082F03AtanP3 q11EdgeS005G018082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_88bdcbc3eb8251c6 : q11EdgeS005G018082F03AtanP4 = N3.frac (255796284630602808104423390445739039646946306937293120129606940875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanP4_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP4 = N3.frac (255796284630602808104423390445739039646946306937293120129606940875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88bdcbc3eb8251c6
  have hBridge2 : q11EdgeS005G018082F03AtanP3 = N3.frac (359683631303719841230583520836010537727933264268265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb8e93e211d9bf96
  have hBridge3 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge10 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359683631303719841230583520836010537727933264268265625 : Int) * (711170212843537225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (255796284630602808104423390445739039646946306937293120129606940875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F03AtanP3 * (q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (255796284630602808104423390445739039646946306937293120129606940875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255796284630602808104423390445739039646946306937293120129606940875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (255796284630602808104423390445739039646946306937293120129606940875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F03AtanP3 * (q11EdgeS005G018082F03AtanDown ^ 2)) = q11EdgeS005G018082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03AtanDown ^ 2) 3 q11EdgeS005G018082F03AtanP3 q11EdgeS005G018082F03AtanP4 q11EdgeS005G018082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_adb7c4506509805b : q11EdgeS005G018082F03AtanP5 = N3.frac (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanP5_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP5 = N3.frac (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adb7c4506509805b
  have hBridge2 : q11EdgeS005G018082F03AtanP4 = N3.frac (255796284630602808104423390445739039646946306937293120129606940875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88bdcbc3eb8251c6
  have hBridge3 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge10 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255796284630602808104423390445739039646946306937293120129606940875390625 : Int) * (711170212843537225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F03AtanP4 * (q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F03AtanP4 * (q11EdgeS005G018082F03AtanDown ^ 2)) = q11EdgeS005G018082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03AtanDown ^ 2) 4 q11EdgeS005G018082F03AtanP4 q11EdgeS005G018082F03AtanP5 q11EdgeS005G018082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b48f243dbba11760 : q11EdgeS005G018082F03AtanP6 = N3.frac (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanP6_exact : (q11EdgeS005G018082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G018082F03AtanP6 = N3.frac (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b48f243dbba11760
  have hBridge2 : q11EdgeS005G018082F03AtanP5 = N3.frac (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adb7c4506509805b
  have hBridge3 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-843309085 : Int) * (-843309085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (711170212843537225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F03AtanDown ^ 2) = (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanDown) := pow_two q11EdgeS005G018082F03AtanDown
  have hBridge10 : (q11EdgeS005G018082F03AtanDown ^ 2) = N3.frac (711170212843537225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181914698185331828830026943546667824324085432835161886426596523184743295610828578603515625 : Int) * (711170212843537225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F03AtanP5 * (q11EdgeS005G018082F03AtanDown ^ 2)) = N3.frac (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F03AtanP5 * (q11EdgeS005G018082F03AtanDown ^ 2)) = q11EdgeS005G018082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F03AtanDown ^ 2) 5 q11EdgeS005G018082F03AtanP5 q11EdgeS005G018082F03AtanP6 q11EdgeS005G018082F03AtanP5_exact hBridge19
def q11EdgeS005G018082F03AtanSeries : QI := ⟨((-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265 : Rat) / (9009 * 2 ^ 520)), ((-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G018082F03AtanShifted : QI := ⟨((3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082F03AtanPositive : QI := ⟨((19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082F03AtanValue : QI := ⟨((45581101451 : Rat) / 34359738368), ((729297623217 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b259d10c81c8c097 : q11EdgeS005G018082F03AtanSeries.lo = N3.frac (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a58557ebb9053b0c : q11EdgeS005G018082F03AtanSeries.hi = N3.frac (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanSeries_exact : atser q11EdgeS005G018082F03AtanRatio = q11EdgeS005G018082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082F03AtanRatio q11EdgeS005G018082F03AtanDown q11EdgeS005G018082F03AtanUp q11EdgeS005G018082F03AtanH0 q11EdgeS005G018082F03AtanP6 q11EdgeS005G018082F03AtanSeries
    q11EdgeS005G018082F03AtanDown_exact q11EdgeS005G018082F03AtanUp_exact q11EdgeS005G018082F03AtanH0_exact q11EdgeS005G018082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F03AtanDown = N3.frac (-843309085) (1099511627776) := by simp only [q11EdgeS005G018082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F03AtanUp = N3.frac (-210827271) (274877906944) := by simp only [q11EdgeS005G018082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F03AtanH0 = N3.frac (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_331075557e720805
  have hBridge7 : q11EdgeS005G018082F03AtanP6 = N3.frac (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b48f243dbba11760
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-843309085 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-843309085 : Int) * (1789498814613719509014747519957073663998870603791644797034452756758957285796315752278185559537189327365608054903552419431593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-1509100607960480427593875982561019030864485009916929504432135067778123834238974533424803329673520155132456389249344554080392912922405 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanH0) = N3.frac (-1509100607960480427593875982561019030864485009916929504432135067778123834238974533424803329673520155132456389249344554080392912922405) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082F03AtanDown) = N3.frac (843309085) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-843309085) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (843309085 : Int) * (129372314627830271693365320003251713152726428502620366501018911933813202067038151658033890122466445556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) = N3.frac (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) / (13 : Rat)) = N3.frac (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-1509100607960480427593875982561019030864485009916929504432135067778123834238974533424803329673520155132456389249344554080392912922405 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanH0) - (((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) / (13 : Rat))) = N3.frac (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-1509100607960480427593875982561019030864485009916929504432135067778123834238974533424803329673520155132456389249344554080392912922405 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (109100848273127661957033308582674399243508189675862701376338910190599591996074052334827792778167716145572921142578125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-23717078961674266763162558410995908819369889220492213466070230966421813538332297563290906038154569207963799986702564167464879066714293449016107305599902912015 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanH0) + (((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) / (13 : Rat))) = N3.frac (-23717078961674266763162558410995908819369889220492213466070230966421813538332297563290906038154569207963799986702564167464879066714293449016107305599902912015) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-210827271 : Int) * 1099511627776 - (-843309085 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082F03AtanUp - q11EdgeS005G018082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-23717078961674266763162558410995908819369889220492213466070230966421813538332297563290906038154569207963799986702564167464879066714293449016107305599902912015 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanH0) + (((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F03AtanUp - q11EdgeS005G018082F03AtanDown)) = N3.frac (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082F03AtanSeries.lo = N3.frac (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b259d10c81c8c097
  have hBridge53 : q11EdgeS005G018082F03AtanSeries.hi = N3.frac (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a58557ebb9053b0c
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanH0) - (((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) / (13 : Rat))) = q11EdgeS005G018082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082F03AtanDown * q11EdgeS005G018082F03AtanH0) + (((-q11EdgeS005G018082F03AtanDown) * q11EdgeS005G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F03AtanUp - q11EdgeS005G018082F03AtanDown)) = q11EdgeS005G018082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_46c2d3a856176913 : q11EdgeS005G018082F03AtanShifted.lo = N3.frac (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56532fd0ed874051 : q11EdgeS005G018082F03AtanShifted.hi = N3.frac (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanShifted_exact : atanS q11EdgeS005G018082F03AtanReduced = q11EdgeS005G018082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082F03AtanReduced q11EdgeS005G018082F03AtanRatio q11EdgeS005G018082F03AtanIndex q11EdgeS005G018082F03AtanSeries q11EdgeS005G018082F03AtanShifted
    q11EdgeS005G018082F03AtanIndex_exact q11EdgeS005G018082F03AtanRatio_exact q11EdgeS005G018082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F03AtanSeries.lo = N3.frac (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b259d10c81c8c097
  have hBridge9 : q11EdgeS005G018082F03AtanSeries.hi = N3.frac (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a58557ebb9053b0c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-23717078961674266763162558410995908819521102996198768405542679132117400255683799914181651742262174937487971021209122804000950387504833903593871374303516193265 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G018082F03AtanSeries.lo) = N3.frac (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-23717078933550434073365784398479099376163253972003092798801505868331668489067323568263637566490731525464800818523683344992126801049202636121399143275534716431 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G018082F03AtanSeries.hi) = N3.frac (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082F03AtanShifted.lo = N3.frac (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46c2d3a856176913
  have hBridge21 : q11EdgeS005G018082F03AtanShifted.hi = N3.frac (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56532fd0ed874051
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G018082F03AtanSeries.lo) = q11EdgeS005G018082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G018082F03AtanSeries.hi) = q11EdgeS005G018082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c1c86259aa910943 : q11EdgeS005G018082F03AtanPositive.lo = N3.frac (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0e2d04959a9fa3 : q11EdgeS005G018082F03AtanPositive.hi = N3.frac (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F03AtanPositive_exact : atanP q11EdgeS005G018082F03AtanMagnitude = q11EdgeS005G018082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082F03AtanMagnitude q11EdgeS005G018082F03AtanReduced q11EdgeS005G018082F03AtanShifted q11EdgeS005G018082F03AtanPositive
    q11EdgeS005G018082F03AtanReduced_exact q11EdgeS005G018082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F03AtanMagnitude = N3.frac (26280247083900902007703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 6548649532650000000000 < (26280247083900902007703 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G018082F03AtanShifted.lo = N3.frac (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46c2d3a856176913
  have hBridge24 : q11EdgeS005G018082F03AtanShifted.hi = N3.frac (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56532fd0ed874051
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3600898261892946583715627789450044510384428730381021017877692179337681140651003675193399065412864518825365530384946405472112189123527259293537755711418871888929571038104410533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F03AtanShifted.hi) = N3.frac (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3600898261879536095228554970630696426713989108778428574840124317836570696486798506636365253502711641596821624170516319553304546160222032816139405844114342355094408197797815899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F03AtanShifted.lo) = N3.frac (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082F03AtanPositive.lo = N3.frac (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1c86259aa910943
  have hBridge46 : q11EdgeS005G018082F03AtanPositive.hi = N3.frac (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0e2d04959a9fa3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F03AtanShifted.hi) = q11EdgeS005G018082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F03AtanShifted.lo) = q11EdgeS005G018082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082F03AtanValue_exact : atanI q11EdgeS005G018082F03AtanArgument = q11EdgeS005G018082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082F03AtanArgument q11EdgeS005G018082F03AtanMagnitude q11EdgeS005G018082F03AtanPositive q11EdgeS005G018082F03AtanValue
    q11EdgeS005G018082F03AtanMagnitude_exact q11EdgeS005G018082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F03AtanArgument = N3.frac (26280247083900902007703) (6548649532650000000000) := by simp only [q11EdgeS005G018082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6548649532650000000000 ≤ (26280247083900902007703 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F03AtanPositive.lo = N3.frac (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1c86259aa910943
  have hBridge10 : q11EdgeS005G018082F03AtanPositive.hi = N3.frac (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0e2d04959a9fa3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1458595246432 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6610401869800790613331547855111789467999034004200269797385151924850698090403127641777919627412960866255793803435982927276848799287089294336392253667938729672957197164899991552 rfl
  have hInt13 : (19560474716567550346257340838415353946545004083550905540010090147334936013533697977415206882287022832661311295612906688938117026336204836113566016267196072254555348694041601627 : Int) * 1099511627776 < ((1458595246432 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8134586123467380440142865134248130913160830092200715546842334042738336595501728890693770503469074409630375265216611412584170332823851458672326098858405462327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G018082F03AtanPositive.lo) = N3.frac (1458595246432) 1099511627776 := root129_rdn_cert (1458595246432 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1458595246434 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6610401983286790863442585250863465000117101866666284449870867147010662025195060265447503846505594564703036067646391642824170956798709215291927062183116326813317128443444330495 rfl
  have hInt17 : (19560474716580960834818138597201042885482815770100297584953457329318051384419040575810185867626699992552213652481746951236355514642773034290269461795055305553434103296979917221 : Int) * 1099511627776 ≤ (1458595246434 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8134586009981380190031827738496455381042762229734700894356618820578372660709796267024186284376440711183133001006202697036848175312231537716791290343227865186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G018082F03AtanPositive.hi) = N3.frac (1458595246434) 1099511627776 := root129_rup_cert (1458595246434 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082F03AtanValue.lo = N3.frac (45581101451) (34359738368) := by simp only [q11EdgeS005G018082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082F03AtanValue.hi = N3.frac (729297623217) (549755813888) := by simp only [q11EdgeS005G018082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1458595246432 : Int) * 34359738368 = (45581101451 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082F03AtanPositive.lo) = q11EdgeS005G018082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1458595246434 : Int) * 549755813888 = (729297623217 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082F03AtanPositive.hi) = q11EdgeS005G018082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082F03 : EV := ⟨⟨((3281468309091 : Rat) / 1099511627776), ((1640734154549 : Rat) / 549755813888)⟩, ⟨((3113645795077 : Rat) / 2199023255552), ((3113645795079 : Rat) / 2199023255552)⟩, ⟨((45581101451 : Rat) / 34359738368), ((729297623217 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082F03AtU_exact : edge q11EdgeS005G018082F03U q11EdgeS005G018082Y = q11EdgeS005G018082F03 := by
  refine q11Edge082_exact q11EdgeS005G018082F03U q11EdgeS005G018082Y q11EdgeS005G018082F03LogArgument q11EdgeS005G018082F03AtanArgument q11EdgeS005G018082F03LogValue q11EdgeS005G018082F03AtanValue q11EdgeS005G018082F03
    q11EdgeS005G018082F03LogArgument_exact q11EdgeS005G018082F03AtanArgument_exact q11EdgeS005G018082F03LogValue_exact q11EdgeS005G018082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F03U = N3.frac (78840741251702706023109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (78840741251702706023109 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082F03LogValue.lo = N3.frac (3113645795077) (1099511627776) := by simp only [q11EdgeS005G018082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082F03LogValue.hi = N3.frac (3113645795079) (1099511627776) := by simp only [q11EdgeS005G018082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3113645795077 : Int) * (2199023255552 : Int) = (3113645795077 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) = N3.frac (3113645795077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3113645795079 : Int) * (2199023255552 : Int) = (3113645795079 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) = N3.frac (3113645795079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082F03AtanValue.lo = N3.frac (45581101451) (34359738368) := by simp only [q11EdgeS005G018082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082F03AtanValue.hi = N3.frac (729297623217) (549755813888) := by simp only [q11EdgeS005G018082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3113645795077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (914622539525 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) - (1 : Rat)) = N3.frac (914622539525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1734581279141810640183714276966400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (78840741251702706023109 : Int) * (914622539525 : Int) * (1734581279141810640183714276966400 : Int) = (2884380759266630248526818676635329 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) - (1 : Rat))) = N3.frac (2884380759266630248526818676635329) (1734581279141810640183714276966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1058704394007452783315255296 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (45581101451 : Int) * (1058704394007452783315255296 : Int) = (1399193712725453375977265625 : Int) * 3943981207934963641 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.lo) = N3.frac (1399193712725453375977265625) (1058704394007452783315255296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1734581279141810640183714276966400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1058704394007452783315255296 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1734581279141810640183714276966400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2884380759266630248526818676635329 : Int) * 1058704394007452783315255296 + (1399193712725453375977265625 : Int) * 1734581279141810640183714276966400) * (1734581279141810640183714276966400 : Int) = (5176819738196013059727970676635329 : Int) * 1734581279141810640183714276966400 * 1058704394007452783315255296 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.lo)) = N3.frac (5176819738196013059727970676635329) (1734581279141810640183714276966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3113645795079 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (914622539527 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) - (1 : Rat)) = N3.frac (914622539527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (78840741251702706023109 : Int) * (914622539527 : Int) * (43364531978545266004592856924160000 : Int) = (72109518981823437695673872327929443 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) - (1 : Rat))) = N3.frac (72109518981823437695673872327929443) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (729297623217 : Int) * (16939270304119244533044084736 : Int) = (22387099403637950810320546875 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.hi) = N3.frac (22387099403637950810320546875) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((72109518981823437695673872327929443 : Int) * 16939270304119244533044084736 + (22387099403637950810320546875 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (129420493455136591770094472327929443 : Int) * 43364531978545266004592856924160000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.hi)) = N3.frac (129420493455136591770094472327929443) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1734581279141810640183714276966400 : Nat) := by decide +kernel
  have hInt79 : (3281468309091 : Int) * 1734581279141810640183714276966400 ≤ (5176819738196013059727970676635329 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5176819738196013059727970676635329 : Int) * 1099511627776 < ((3281468309091 : Int)+1) * 1734581279141810640183714276966400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.lo))) = N3.frac (3281468309091) 1099511627776 := root129_rdn_cert (3281468309091 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((3281468309098 : Int)-1) * 43364531978545266004592856924160000 < (129420493455136591770094472327929443 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (129420493455136591770094472327929443 : Int) * 1099511627776 ≤ (3281468309098 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.hi))) = N3.frac (3281468309098) 1099511627776 := root129_rup_cert (3281468309098 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082F03.g.lo = N3.frac (3281468309091) (1099511627776) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3281468309091 : Int) * 1099511627776 = (3281468309091 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.lo))) = q11EdgeS005G018082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082F03.g.hi = N3.frac (1640734154549) (549755813888) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3281468309098 : Int) * 549755813888 = (1640734154549 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F03AtanValue.hi))) = q11EdgeS005G018082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082F03.l.lo = N3.frac (3113645795077) (2199023255552) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3113645795077 : Int) * 2199023255552 = (3113645795077 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.lo) = q11EdgeS005G018082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082F03.l.hi = N3.frac (3113645795079) (2199023255552) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3113645795079 : Int) * 2199023255552 = (3113645795079 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F03LogValue.hi) = q11EdgeS005G018082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082F03.a.lo = N3.frac (45581101451) (34359738368) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (45581101451 : Int) * 34359738368 = (45581101451 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082F03AtanValue.lo = q11EdgeS005G018082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082F03.a.hi = N3.frac (729297623217) (549755813888) := by simp only [q11EdgeS005G018082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (729297623217 : Int) * 549755813888 = (729297623217 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082F03AtanValue.hi = q11EdgeS005G018082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082F03_exact : edge (q11EdgeS005G018082X + frequencyEdge 3) q11EdgeS005G018082Y = q11EdgeS005G018082F03 := by
  rw [q11EdgeS005G018082F03U_exact]
  exact q11EdgeS005G018082F03AtU_exact

end Li2Lean.P0.Q11Data
end
