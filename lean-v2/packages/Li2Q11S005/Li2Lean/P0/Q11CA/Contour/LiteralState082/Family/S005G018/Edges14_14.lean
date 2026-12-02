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

def q11EdgeS005G018082E0U : Rat := ((9821070112840842305609 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082E0LogArgument : Rat := ((482416714474629205761952955499317858952860881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082E0AtanArgument : Rat := ((9821070112840842305609 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082E0U_exact : q11EdgeS005G018082X = q11EdgeS005G018082E0U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0U = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9821070112840842305609 : Int) * 19719906039674818205000 = (9821070112840842305609 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082X = q11EdgeS005G018082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G018082E0LogArgument_exact : q11EdgeS005G018082E0U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082E0LogArgument := by
  have hBridge1 : q11EdgeS005G018082E0U = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9821070112840842305609 : Int) * (9821070112840842305609 : Int) * (388874694213603372713468659599799422025000000 : Int) = (96453418161335635017750455499317858952860881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0U * q11EdgeS005G018082E0U) = N3.frac (96453418161335635017750455499317858952860881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0U ^ 2) = (q11EdgeS005G018082E0U * q11EdgeS005G018082E0U) := pow_two q11EdgeS005G018082E0U
  have hBridge8 : (q11EdgeS005G018082E0U ^ 2) = N3.frac (96453418161335635017750455499317858952860881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((96453418161335635017750455499317858952860881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (482416714474629205761952955499317858952860881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082E0U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082E0LogArgument = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (482416714474629205761952955499317858952860881 : Int) * 388874694213603372713468659599799422025000000 = (482416714474629205761952955499317858952860881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082E0U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082E0AtanArgument_exact : q11EdgeS005G018082E0U / q11EdgeS005G018082Y = q11EdgeS005G018082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G018082E0U = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9821070112840842305609 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (9821070112840842305609 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0U / q11EdgeS005G018082Y) = N3.frac (9821070112840842305609) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082E0AtanArgument = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9821070112840842305609 : Int) * 19645948597950000000000 = (9821070112840842305609 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082E0U / q11EdgeS005G018082Y) = q11EdgeS005G018082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082E0LogK : Int := 0
def q11EdgeS005G018082E0LogDown : Rat := ((681997048009 : Rat) / 549755813888)
def q11EdgeS005G018082E0LogUp : Rat := ((1363994096019 : Rat) / 1099511627776)
def q11EdgeS005G018082E0LogY : Rat := ((132241234121 : Rat) / 1231752861897)
theorem q11EdgeS005G018082E0LogK_exact : logRed q11EdgeS005G018082E0LogArgument = q11EdgeS005G018082E0LogK := by
  have hBridge1 : q11EdgeS005G018082E0LogArgument = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (139769759609716330688273698433658201320601521 : Int) * 482416714474629205761952955499317858952860881 + (-173390732843087082913473685990458158775112270 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082E0LogArgument.num = (482416714474629205761952955499317858952860881 : Int) ∧ q11EdgeS005G018082E0LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (139769759609716330688273698433658201320601521) (-173390732843087082913473685990458158775112270) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 482416714474629205761952955499317858952860881 := by decide +kernel
  have hInt6 : (482416714474629205761952955499317858952860881 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 482416714474629205761952955499317858952860881 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (482416714474629205761952955499317858952860881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (482416714474629205761952955499317858952860881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082E0LogArgument / pow2z (0 : Int)) = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (482416714474629205761952955499317858952860881 : Int) * 3 ≤ (4 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082E0LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 388874694213603372713468659599799422025000000 ≤ (482416714474629205761952955499317858952860881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 482416714474629205761952955499317858952860881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082E0LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082E0LogDown_exact : rdn (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK) = q11EdgeS005G018082E0LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G018082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogArgument = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (482416714474629205761952955499317858952860881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (482416714474629205761952955499317858952860881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK) = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : (1363994096018 : Int) * 388874694213603372713468659599799422025000000 ≤ (482416714474629205761952955499317858952860881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (482416714474629205761952955499317858952860881 : Int) * 1099511627776 < ((1363994096018 : Int)+1) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK)) = N3.frac (1363994096018) 1099511627776 := root129_rdn_cert (1363994096018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082E0LogDown = N3.frac (681997048009) (549755813888) := by simp only [q11EdgeS005G018082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1363994096018 : Int) * 549755813888 = (681997048009 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK)) = q11EdgeS005G018082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082E0LogUp_exact : rup (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK) = q11EdgeS005G018082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G018082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogArgument = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (482416714474629205761952955499317858952860881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (482416714474629205761952955499317858952860881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK) = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : ((1363994096019 : Int)-1) * 388874694213603372713468659599799422025000000 < (482416714474629205761952955499317858952860881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (482416714474629205761952955499317858952860881 : Int) * 1099511627776 ≤ (1363994096019 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK)) = N3.frac (1363994096019) 1099511627776 := root129_rup_cert (1363994096019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082E0LogUp = N3.frac (1363994096019) (1099511627776) := by simp only [q11EdgeS005G018082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1363994096019 : Int) * 1099511627776 = (1363994096019 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082E0LogArgument / pow2z q11EdgeS005G018082E0LogK)) = q11EdgeS005G018082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082E0LogY_exact : logCoordinate q11EdgeS005G018082E0LogDown = q11EdgeS005G018082E0LogY := by
  have hBridge1 : q11EdgeS005G018082E0LogDown = N3.frac (681997048009) (549755813888) := by simp only [q11EdgeS005G018082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((681997048009 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (132241234121 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082E0LogDown - (1 : Rat)) = N3.frac (132241234121) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((681997048009 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1231752861897 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082E0LogDown + (1 : Rat)) = N3.frac (1231752861897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132241234121 : Int) * 549755813888 * (1231752861897 : Int) = (132241234121 : Int) * 549755813888 * (1231752861897 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082E0LogDown - (1 : Rat)) / (q11EdgeS005G018082E0LogDown + (1 : Rat))) = N3.frac (132241234121) (1231752861897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082E0LogDown = ((q11EdgeS005G018082E0LogDown - (1 : Rat)) / (q11EdgeS005G018082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082E0LogDown = N3.frac (132241234121) (1231752861897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132241234121 : Int) * 1231752861897 = (132241234121 : Int) * 1231752861897 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082E0LogDown = q11EdgeS005G018082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082E0LogH0 : Rat := ((1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836 : Rat) / 1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955)
def q11EdgeS005G018082E0LogH1 : Rat := ((228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641 : Rat) / 680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995)
def q11EdgeS005G018082E0LogH2 : Rat := ((90386579870700516737005203412317533076625244554697761935106984424365627936 : Rat) / 448209394158536409981471485814907205140136650038451304213288192821599234555)
def q11EdgeS005G018082E0LogH3 : Rat := ((8516833719828712222692205479704528974740947223005 : Rat) / 59083170261057819983730499067481834723135646275279)
def q11EdgeS005G018082E0LogH4 : Rat := ((623953923582316878170684 : Rat) / 5563122080235316499608233)
def q11EdgeS005G018082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082E0LogP1 : Rat := ((17487744001845134642641 : Rat) / 1517215112791449954438609)
def q11EdgeS005G018082E0LogP2 : Rat := ((305821190274070484555479105657473930775454881 : Rat) / 2301941698482772207158331132499292261940349854881)
def q11EdgeS005G018082E0LogP3 : Rat := ((5348122685852515744490564705455575437430721885090606513868154180721 : Rat) / 3492540733702881116738738850505770429663402467832088084778869034973500529)
def q11EdgeS005G018082E0LogP4 : Rat := ((93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161 : Rat) / 5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161)
def q11EdgeS005G018082E0LogP5 : Rat := ((1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201 : Rat) / 8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049)
def q11EdgeS005G018082E0LogP6 : Rat := ((28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841 : Rat) / 12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841)
theorem q11EdgeS005G018082E0LogH6_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 6 0 = q11EdgeS005G018082E0LogH6 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082E0LogH5_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 5 1 = q11EdgeS005G018082E0LogH5 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17487744001845134642641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1517215112791449954438609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH6)) = q11EdgeS005G018082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 5 0 q11EdgeS005G018082E0LogH6 q11EdgeS005G018082E0LogH5 q11EdgeS005G018082E0LogH6_exact hBridge32
theorem q11EdgeS005G018082E0LogH4_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 4 2 = q11EdgeS005G018082E0LogH4 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH4 = N3.frac (623953923582316878170684) (5563122080235316499608233) := by simp only [q11EdgeS005G018082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16689366240705949498824699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17487744001845134642641 : Int) * (1 : Int) * (16689366240705949498824699 : Int) = (17487744001845134642641 : Int) * 1517215112791449954438609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH5) = N3.frac (17487744001845134642641) (16689366240705949498824699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16689366240705949498824699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5563122080235316499608233 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16689366240705949498824699 + (17487744001845134642641 : Int) * 9) * (5563122080235316499608233 : Int) = (623953923582316878170684 : Int) * 9 * 16689366240705949498824699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH5)) = N3.frac (623953923582316878170684) (5563122080235316499608233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5563122080235316499608233 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5563122080235316499608233 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (623953923582316878170684 : Int) * 5563122080235316499608233 = (623953923582316878170684 : Int) * 5563122080235316499608233 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH5)) = q11EdgeS005G018082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 4 1 q11EdgeS005G018082E0LogH5 q11EdgeS005G018082E0LogH4 q11EdgeS005G018082E0LogH5_exact hBridge32
theorem q11EdgeS005G018082E0LogH3_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 3 3 = q11EdgeS005G018082E0LogH3 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH3 = N3.frac (8516833719828712222692205479704528974740947223005) (59083170261057819983730499067481834723135646275279) := by simp only [q11EdgeS005G018082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E0LogH4 = N3.frac (623953923582316878170684) (5563122080235316499608233) := by simp only [q11EdgeS005G018082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5563122080235316499608233 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8440452894436831426247214152497404960447949467897 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17487744001845134642641 : Int) * (623953923582316878170684 : Int) * (8440452894436831426247214152497404960447949467897 : Int) = (10911546484554399492141618172446287756142536444 : Int) * 1517215112791449954438609 * 5563122080235316499608233 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH4) = N3.frac (10911546484554399492141618172446287756142536444) (8440452894436831426247214152497404960447949467897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8440452894436831426247214152497404960447949467897 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59083170261057819983730499067481834723135646275279 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8440452894436831426247214152497404960447949467897 + (10911546484554399492141618172446287756142536444 : Int) * 7) * (59083170261057819983730499067481834723135646275279 : Int) = (8516833719828712222692205479704528974740947223005 : Int) * 7 * 8440452894436831426247214152497404960447949467897 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH4)) = N3.frac (8516833719828712222692205479704528974740947223005) (59083170261057819983730499067481834723135646275279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59083170261057819983730499067481834723135646275279 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59083170261057819983730499067481834723135646275279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8516833719828712222692205479704528974740947223005 : Int) * 59083170261057819983730499067481834723135646275279 = (8516833719828712222692205479704528974740947223005 : Int) * 59083170261057819983730499067481834723135646275279 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH4)) = q11EdgeS005G018082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 3 2 q11EdgeS005G018082E0LogH4 q11EdgeS005G018082E0LogH3 q11EdgeS005G018082E0LogH4_exact hBridge32
theorem q11EdgeS005G018082E0LogH2_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 2 4 = q11EdgeS005G018082E0LogH2 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH2 = N3.frac (90386579870700516737005203412317533076625244554697761935106984424365627936) (448209394158536409981471485814907205140136650038451304213288192821599234555) := by simp only [q11EdgeS005G018082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E0LogH3 = N3.frac (8516833719828712222692205479704528974740947223005) (59083170261057819983730499067481834723135646275279) := by simp only [q11EdgeS005G018082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59083170261057819983730499067481834723135646275279 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (89641878831707281996294297162981441028027330007690260842657638564319846911 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17487744001845134642641 : Int) * (8516833719828712222692205479704528974740947223005 : Int) * (89641878831707281996294297162981441028027330007690260842657638564319846911 : Int) = (148940207798646948142181249867218409719582909401500218489869172009156205 : Int) * 1517215112791449954438609 * 59083170261057819983730499067481834723135646275279 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH3) = N3.frac (148940207798646948142181249867218409719582909401500218489869172009156205) (89641878831707281996294297162981441028027330007690260842657638564319846911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89641878831707281996294297162981441028027330007690260842657638564319846911 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (448209394158536409981471485814907205140136650038451304213288192821599234555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 89641878831707281996294297162981441028027330007690260842657638564319846911 + (148940207798646948142181249867218409719582909401500218489869172009156205 : Int) * 5) * (448209394158536409981471485814907205140136650038451304213288192821599234555 : Int) = (90386579870700516737005203412317533076625244554697761935106984424365627936 : Int) * 5 * 89641878831707281996294297162981441028027330007690260842657638564319846911 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH3)) = N3.frac (90386579870700516737005203412317533076625244554697761935106984424365627936) (448209394158536409981471485814907205140136650038451304213288192821599234555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (448209394158536409981471485814907205140136650038451304213288192821599234555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (448209394158536409981471485814907205140136650038451304213288192821599234555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (90386579870700516737005203412317533076625244554697761935106984424365627936 : Int) * 448209394158536409981471485814907205140136650038451304213288192821599234555 = (90386579870700516737005203412317533076625244554697761935106984424365627936 : Int) * 448209394158536409981471485814907205140136650038451304213288192821599234555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH3)) = q11EdgeS005G018082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 2 3 q11EdgeS005G018082E0LogH3 q11EdgeS005G018082E0LogH2 q11EdgeS005G018082E0LogH3_exact hBridge32
theorem q11EdgeS005G018082E0LogH1_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 1 5 = q11EdgeS005G018082E0LogH1 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH1 = N3.frac (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641) (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995) := by simp only [q11EdgeS005G018082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E0LogH2 = N3.frac (90386579870700516737005203412317533076625244554697761935106984424365627936) (448209394158536409981471485814907205140136650038451304213288192821599234555) := by simp only [q11EdgeS005G018082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (448209394158536409981471485814907205140136650038451304213288192821599234555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17487744001845134642641 : Int) * (90386579870700516737005203412317533076625244554697761935106984424365627936 : Int) * (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) = (1580657369981139147113729525878403600534298685880906075975807042371189582081971409994814926418976 : Int) * 1517215112791449954438609 * 448209394158536409981471485814907205140136650038451304213288192821599234555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH2) = N3.frac (1580657369981139147113729525878403600534298685880906075975807042371189582081971409994814926418976) (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 + (1580657369981139147113729525878403600534298685880906075975807042371189582081971409994814926418976 : Int) * 3) * (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) = (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641 : Int) * 3 * 680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH2)) = N3.frac (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641) (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641 : Int) * 680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 = (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641 : Int) * 680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH2)) = q11EdgeS005G018082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 1 4 q11EdgeS005G018082E0LogH2 q11EdgeS005G018082E0LogH1 q11EdgeS005G018082E0LogH2_exact hBridge32
theorem q11EdgeS005G018082E0LogH0_exact : hsum (q11EdgeS005G018082E0LogY ^ 2) 0 6 = q11EdgeS005G018082E0LogH0 := by
  have hBridge1 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge8 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E0LogH0 = N3.frac (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836) (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955) := by simp only [q11EdgeS005G018082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E0LogH1 = N3.frac (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641) (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995) := by simp only [q11EdgeS005G018082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17487744001845134642641 : Int) * (228257346207458229017729183800916100621328495395085589207464705791591960635936158250087741306063641 : Int) * (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) = (3991706037016565936680100883686930207149853602782793793562787126668601876389717971131498999953932669977562590842938315881 : Int) * 1517215112791449954438609 * 680030066512431269611846362825113091062382590127614049394466696247662313161562560520278779138933995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH1) = N3.frac (3991706037016565936680100883686930207149853602782793793562787126668601876389717971131498999953932669977562590842938315881) (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 + (3991706037016565936680100883686930207149853602782793793562787126668601876389717971131498999953932669977562590842938315881 : Int) * 1) * (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) = (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836 : Int) * 1 * 1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH1)) = N3.frac (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836) (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836 : Int) * 1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 = (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836 : Int) * 1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082E0LogY ^ 2) * q11EdgeS005G018082E0LogH1)) = q11EdgeS005G018082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 0 5 q11EdgeS005G018082E0LogH1 q11EdgeS005G018082E0LogH0 q11EdgeS005G018082E0LogH1_exact hBridge32
theorem q11EdgeS005G018082E0LogP0_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082E0LogP0 := by
  have hBridge1 : q11EdgeS005G018082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082E0LogP1_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082E0LogP1 := by
  have hBridge1 : q11EdgeS005G018082E0LogP1 = N3.frac (17487744001845134642641) (1517215112791449954438609) := by simp only [q11EdgeS005G018082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge10 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17487744001845134642641 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1 * 1517215112791449954438609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogP0 * (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17487744001845134642641 : Int) * 1517215112791449954438609 = (17487744001845134642641 : Int) * 1517215112791449954438609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E0LogP0 * (q11EdgeS005G018082E0LogY ^ 2)) = q11EdgeS005G018082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 0 q11EdgeS005G018082E0LogP0 q11EdgeS005G018082E0LogP1 q11EdgeS005G018082E0LogP0_exact hBridge19
theorem q11EdgeS005G018082E0LogP2_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082E0LogP2 := by
  have hBridge1 : q11EdgeS005G018082E0LogP2 = N3.frac (305821190274070484555479105657473930775454881) (2301941698482772207158331132499292261940349854881) := by simp only [q11EdgeS005G018082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0LogP1 = N3.frac (17487744001845134642641) (1517215112791449954438609) := by simp only [q11EdgeS005G018082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge10 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge9.trans hBridge8
  have hInt11 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2301941698482772207158331132499292261940349854881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17487744001845134642641 : Int) * (17487744001845134642641 : Int) * (2301941698482772207158331132499292261940349854881 : Int) = (305821190274070484555479105657473930775454881 : Int) * 1517215112791449954438609 * 1517215112791449954438609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogP1 * (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (305821190274070484555479105657473930775454881) (2301941698482772207158331132499292261940349854881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301941698482772207158331132499292261940349854881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2301941698482772207158331132499292261940349854881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (305821190274070484555479105657473930775454881 : Int) * 2301941698482772207158331132499292261940349854881 = (305821190274070484555479105657473930775454881 : Int) * 2301941698482772207158331132499292261940349854881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E0LogP1 * (q11EdgeS005G018082E0LogY ^ 2)) = q11EdgeS005G018082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 1 q11EdgeS005G018082E0LogP1 q11EdgeS005G018082E0LogP2 q11EdgeS005G018082E0LogP1_exact hBridge19
theorem q11EdgeS005G018082E0LogP3_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082E0LogP3 := by
  have hBridge1 : q11EdgeS005G018082E0LogP3 = N3.frac (5348122685852515744490564705455575437430721885090606513868154180721) (3492540733702881116738738850505770429663402467832088084778869034973500529) := by simp only [q11EdgeS005G018082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0LogP2 = N3.frac (305821190274070484555479105657473930775454881) (2301941698482772207158331132499292261940349854881) := by simp only [q11EdgeS005G018082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge10 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge9.trans hBridge8
  have hInt11 : (2301941698482772207158331132499292261940349854881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3492540733702881116738738850505770429663402467832088084778869034973500529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (305821190274070484555479105657473930775454881 : Int) * (17487744001845134642641 : Int) * (3492540733702881116738738850505770429663402467832088084778869034973500529 : Int) = (5348122685852515744490564705455575437430721885090606513868154180721 : Int) * 2301941698482772207158331132499292261940349854881 * 1517215112791449954438609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogP2 * (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (5348122685852515744490564705455575437430721885090606513868154180721) (3492540733702881116738738850505770429663402467832088084778869034973500529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3492540733702881116738738850505770429663402467832088084778869034973500529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3492540733702881116738738850505770429663402467832088084778869034973500529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5348122685852515744490564705455575437430721885090606513868154180721 : Int) * 3492540733702881116738738850505770429663402467832088084778869034973500529 = (5348122685852515744490564705455575437430721885090606513868154180721 : Int) * 3492540733702881116738738850505770429663402467832088084778869034973500529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E0LogP2 * (q11EdgeS005G018082E0LogY ^ 2)) = q11EdgeS005G018082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 2 q11EdgeS005G018082E0LogP2 q11EdgeS005G018082E0LogP3 q11EdgeS005G018082E0LogP2_exact hBridge19
theorem q11EdgeS005G018082E0LogP4_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082E0LogP4 := by
  have hBridge1 : q11EdgeS005G018082E0LogP4 = N3.frac (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161) (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161) := by simp only [q11EdgeS005G018082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0LogP3 = N3.frac (5348122685852515744490564705455575437430721885090606513868154180721) (3492540733702881116738738850505770429663402467832088084778869034973500529) := by simp only [q11EdgeS005G018082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge10 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge9.trans hBridge8
  have hInt11 : (3492540733702881116738738850505770429663402467832088084778869034973500529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5348122685852515744490564705455575437430721885090606513868154180721 : Int) * (17487744001845134642641 : Int) * (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 : Int) = (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161 : Int) * 3492540733702881116738738850505770429663402467832088084778869034973500529 * 1517215112791449954438609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogP3 * (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161) (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161 : Int) * 5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 = (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161 : Int) * 5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E0LogP3 * (q11EdgeS005G018082E0LogY ^ 2)) = q11EdgeS005G018082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 3 q11EdgeS005G018082E0LogP3 q11EdgeS005G018082E0LogP4 q11EdgeS005G018082E0LogP3_exact hBridge19
theorem q11EdgeS005G018082E0LogP5_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082E0LogP5 := by
  have hBridge1 : q11EdgeS005G018082E0LogP5 = N3.frac (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201) (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049) := by simp only [q11EdgeS005G018082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0LogP4 = N3.frac (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161) (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161) := by simp only [q11EdgeS005G018082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge10 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge9.trans hBridge8
  have hInt11 : (5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93526600420649223536381112729083930794873542669506695799900044180850646898834932466724161 : Int) * (17487744001845134642641 : Int) * (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 : Int) = (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201 : Int) * 5298935583213750152819582047987894216070513689306083501775065165566199842817370601456717759524161 * 1517215112791449954438609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogP4 * (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201) (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201 : Int) * 8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 = (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201 : Int) * 8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E0LogP4 * (q11EdgeS005G018082E0LogY ^ 2)) = q11EdgeS005G018082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 4 q11EdgeS005G018082E0LogP4 q11EdgeS005G018082E0LogP5 q11EdgeS005G018082E0LogP4_exact hBridge19
theorem q11EdgeS005G018082E0LogP6_exact : (q11EdgeS005G018082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082E0LogP6 := by
  have hBridge1 : q11EdgeS005G018082E0LogP6 = N3.frac (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841) (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841) := by simp only [q11EdgeS005G018082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E0LogP5 = N3.frac (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201) (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049) := by simp only [q11EdgeS005G018082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge10 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge9.trans hBridge8
  have hInt11 : (8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1635569245519175105447589791188375826952225241471904271662813100545911078864373167176436114179020453430655549201 : Int) * (17487744001845134642641 : Int) * (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 : Int) = (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841 : Int) * 8039625148560277583957825860565493220636865359369859096801149712134706660198970139391101938450994704221741805125726732049 * 1517215112791449954438609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E0LogP5 * (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841) (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841 : Int) * 12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 = (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841 : Int) * 12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E0LogP5 * (q11EdgeS005G018082E0LogY ^ 2)) = q11EdgeS005G018082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0LogY ^ 2) 5 q11EdgeS005G018082E0LogP5 q11EdgeS005G018082E0LogP6 q11EdgeS005G018082E0LogP5_exact hBridge19
def q11EdgeS005G018082E0LogPositive : QI := ⟨((118500483889 : Rat) / 549755813888), ((237000967781 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082E0LogPositive_exact : logPos q11EdgeS005G018082E0LogArgument q11EdgeS005G018082E0LogK = q11EdgeS005G018082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082E0LogArgument q11EdgeS005G018082E0LogK q11EdgeS005G018082E0LogDown q11EdgeS005G018082E0LogUp q11EdgeS005G018082E0LogY q11EdgeS005G018082E0LogH0 q11EdgeS005G018082E0LogP6 q11EdgeS005G018082E0LogPositive
    q11EdgeS005G018082E0LogDown_exact q11EdgeS005G018082E0LogUp_exact q11EdgeS005G018082E0LogY_exact q11EdgeS005G018082E0LogH0_exact q11EdgeS005G018082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E0LogDown = N3.frac (681997048009) (549755813888) := by simp only [q11EdgeS005G018082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082E0LogUp = N3.frac (1363994096019) (1099511627776) := by simp only [q11EdgeS005G018082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082E0LogY = N3.frac (132241234121) (1231752861897) := by simp only [q11EdgeS005G018082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082E0LogH0 = N3.frac (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836) (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955) := by simp only [q11EdgeS005G018082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082E0LogP6 = N3.frac (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841) (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841) := by simp only [q11EdgeS005G018082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (681997048009 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1231752861897 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1231752861897 ≤ (132241234121 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (132241234121 : Int) * (1035743600102252189211267752989591893522214241388581377883043666850622623268590885859656247767831586378434427581977868928836 : Int) * (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) = (136968011910449331292872049254314219267514836809787798128692348904059513058280909602733590209646200466769381643314955285258852964013156 : Int) * 1231752861897 * 1031751894065235623274587652105904963315064387785798584089480879723954021392201167888524748767877653708456864991134930612955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0) = N3.frac (136968011910449331292872049254314219267514836809787798128692348904059513058280909602733590209646200466769381643314955285258852964013156) (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (136968011910449331292872049254314219267514836809787798128692348904059513058280909602733590209646200466769381643314955285258852964013156 : Int) * (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) = (273936023820898662585744098508628438535029673619575596257384697808119026116561819205467180419292400933538763286629910570517705928026312 : Int) * 1 * 1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) = N3.frac (273936023820898662585744098508628438535029673619575596257384697808119026116561819205467180419292400933538763286629910570517705928026312) (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15024725285508775963429172192557028027964927630090168718275649246047610861122043024291252064135874600700123124240218087544015904418882601622551514106437118377 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132241234121 : Int) * (28602416262930326810586088834018914319247938895375542072448731843329479227068521508564895549042042660890899574046694953249350728079841 : Int) * (15024725285508775963429172192557028027964927630090168718275649246047610861122043024291252064135874600700123124240218087544015904418882601622551514106437118377 : Int) = (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * 1231752861897 * 12197840776573859150827188973149898386190530453882390374365158531782832739945908724428586440542014347741739285731505151537744862189141251963279841 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) = N3.frac (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761) (15024725285508775963429172192557028027964927630090168718275649246047610861122043024291252064135874600700123124240218087544015904418882601622551514106437118377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1231752861897 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (132241234121 : Int) * (132241234121 : Int) * (1517215112791449954438609 : Int) = (17487744001845134642641 : Int) * 1231752861897 * 1231752861897 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) = N3.frac (17487744001845134642641) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082E0LogY ^ 2) = (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogY) := pow_two q11EdgeS005G018082E0LogY
  have hBridge38 : (q11EdgeS005G018082E0LogY ^ 2) = N3.frac (17487744001845134642641) (1517215112791449954438609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1517215112791449954438609 - (17487744001845134642641 : Int) * 1) * (1517215112791449954438609 : Int) = (1499727368789604819795968 : Int) * 1 * 1517215112791449954438609 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2)) = N3.frac (1499727368789604819795968) (1517215112791449954438609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15024725285508775963429172192557028027964927630090168718275649246047610861122043024291252064135874600700123124240218087544015904418882601622551514106437118377 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1517215112791449954438609 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14851547107097667991609137715845468626895297102521887638582198923034595169979191292775546307667247694385861721751306242739656765166332100501731360646054805504 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1499727368789604819795968 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * 1517215112791449954438609 * (14851547107097667991609137715845468626895297102521887638582198923034595169979191292775546307667247694385861721751306242739656765166332100501731360646054805504 : Int) = (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * 15024725285508775963429172192557028027964927630090168718275649246047610861122043024291252064135874600700123124240218087544015904418882601622551514106437118377 * (1499727368789604819795968 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))) = N3.frac (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761) (14851547107097667991609137715845468626895297102521887638582198923034595169979191292775546307667247694385861721751306242739656765166332100501731360646054805504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14851547107097667991609137715845468626895297102521887638582198923034595169979191292775546307667247694385861721751306242739656765166332100501731360646054805504 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * (7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 : Int) = (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * 1 * 14851547107097667991609137715845468626895297102521887638582198923034595169979191292775546307667247694385861721751306242739656765166332100501731360646054805504 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2)))) = N3.frac (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761) (7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082E0LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082E0LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082E0LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1363994096019 : Int) * 549755813888 - (681997048009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082E0LogUp - q11EdgeS005G018082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1363994096018 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (681997048009 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1363994096018 : Int) = (1 : Int) * 1099511627776 * (681997048009 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082E0LogUp - q11EdgeS005G018082E0LogDown) / q11EdgeS005G018082E0LogDown) = N3.frac (1) (1363994096018) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((273936023820898662585744098508628438535029673619575596257384697808119026116561819205467180419292400933538763286629910570517705928026312 : Int) * 7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 - (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * 1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635) * (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) = (616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039 : Int) * 1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 * 7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) = N3.frac (616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039) (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082E0LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039 : Int) * 1 + (0 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) * (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) = (616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogK : Rat) * L2.lo)) = N3.frac (616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039) (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((273936023820898662585744098508628438535029673619575596257384697808119026116561819205467180419292400933538763286629910570517705928026312 : Int) * 7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 + (3782418825452467241269758194725199157833906024110059183419978291463281554607774473323454459022779600790943261009808162698916539323248062461454761 : Int) * 1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635) * (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) = (616244028333860520286543335500253348342513874128974804540256522083368770636906396126220141427125995650538550247831731211520979393522515237282095203222823348009 : Int) * 1270863348282504348584107883154026237496427356147983616965828483533041605194685748823036135960146224498145258724406998316591837674075635 * 7425773553548833995804568857922734313447648551260943819291099461517297584989595646387773153833623847192930860875653121369828382583166050250865680323027402752 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) = N3.frac (616244028333860520286543335500253348342513874128974804540256522083368770636906396126220141427125995650538550247831731211520979393522515237282095203222823348009) (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1363994096018 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((616244028333860520286543335500253348342513874128974804540256522083368770636906396126220141427125995650538550247831731211520979393522515237282095203222823348009 : Int) * 1363994096018 + (1 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) * (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) = (616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 * 1363994096018 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogUp - q11EdgeS005G018082E0LogDown) / q11EdgeS005G018082E0LogDown)) = N3.frac (616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649) (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082E0LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649 : Int) * 1 + (0 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) * (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Int) = (616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogUp - q11EdgeS005G018082E0LogDown) / q11EdgeS005G018082E0LogDown)) + ((q11EdgeS005G018082E0LogK : Rat) * L2.hi)) = N3.frac (616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649) (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Nat) := by decide +kernel
  have hInt113 : (237000967778 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 ≤ (616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (616244028330948057790944935724475634532575470777442696901691776512135387352479669329172155082666935717091009955222704900543427108244349502003194195127503182039 : Int) * 1099511627776 < ((237000967778 : Int)+1) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogK : Rat) * L2.lo))) = N3.frac (237000967778) 1099511627776 := root129_rdn_cert (237000967778 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 : Nat) := by decide +kernel
  have hInt117 : ((237000967781 : Int)-1) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 < (616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (616244028335956513829669766455573614811691089624951668954270730405114187886053156406432052724735804557562564683773135844690433499671618212126522298015309604649 : Int) * 1099511627776 ≤ (237000967781 : Int) * 2858922818116301088384759010300252710677344692235463370427073292684159570220994323859292664225945181169278381437126451727383927294518929346583286924365550059520 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogUp - q11EdgeS005G018082E0LogDown) / q11EdgeS005G018082E0LogDown)) + ((q11EdgeS005G018082E0LogK : Rat) * L2.hi))) = N3.frac (237000967781) 1099511627776 := root129_rup_cert (237000967781 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082E0LogPositive.lo = N3.frac (118500483889) (549755813888) := by simp only [q11EdgeS005G018082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082E0LogPositive.hi = N3.frac (237000967781) (1099511627776) := by simp only [q11EdgeS005G018082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (237000967778 : Int) * 549755813888 = (118500483889 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogK : Rat) * L2.lo))) = q11EdgeS005G018082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (237000967781 : Int) * 1099511627776 = (237000967781 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082E0LogY * q11EdgeS005G018082E0LogP6) / ((1 : Rat) - (q11EdgeS005G018082E0LogY ^ 2))))) + ((q11EdgeS005G018082E0LogUp - q11EdgeS005G018082E0LogDown) / q11EdgeS005G018082E0LogDown)) + ((q11EdgeS005G018082E0LogK : Rat) * L2.hi))) = q11EdgeS005G018082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082E0LogValue : QI := ⟨((118500483889 : Rat) / 549755813888), ((237000967781 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082E0LogValue_exact : logI q11EdgeS005G018082E0LogArgument = q11EdgeS005G018082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082E0LogArgument q11EdgeS005G018082E0LogK q11EdgeS005G018082E0LogPositive q11EdgeS005G018082E0LogValue q11EdgeS005G018082E0LogK_exact q11EdgeS005G018082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E0LogArgument = N3.frac (482416714474629205761952955499317858952860881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (482416714474629205761952955499317858952860881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082E0LogPositive.lo = N3.frac (118500483889) (549755813888) := by simp only [q11EdgeS005G018082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082E0LogPositive.hi = N3.frac (237000967781) (1099511627776) := by simp only [q11EdgeS005G018082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082E0LogValue.lo = N3.frac (118500483889) (549755813888) := by simp only [q11EdgeS005G018082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082E0LogValue.hi = N3.frac (237000967781) (1099511627776) := by simp only [q11EdgeS005G018082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (118500483889 : Int) * 549755813888 = (118500483889 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082E0LogPositive.lo = q11EdgeS005G018082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (237000967781 : Int) * 1099511627776 = (237000967781 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082E0LogPositive.hi = q11EdgeS005G018082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082E0AtanMagnitude : Rat := ((9821070112840842305609 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082E0AtanReduced : Rat := ((9821070112840842305609 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082E0AtanRatio : Rat := ((-3808372268315388782 : Rat) / 49112967308740842305609)
def q11EdgeS005G018082E0AtanDown : Rat := ((-85259553 : Rat) / 1099511627776)
def q11EdgeS005G018082E0AtanUp : Rat := ((-2664361 : Rat) / 34359738368)
def q11EdgeS005G018082E0AtanIndex : Nat := 2
theorem q11EdgeS005G018082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082E0AtanArgument = q11EdgeS005G018082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082E0AtanArgument = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 19645948597950000000000 ≤ (9821070112840842305609 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082E0AtanMagnitude = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9821070112840842305609 : Int) * 19645948597950000000000 = (9821070112840842305609 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082E0AtanArgument = q11EdgeS005G018082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082E0AtanMagnitude = q11EdgeS005G018082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G018082E0AtanMagnitude = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9821070112840842305609 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082E0AtanReduced = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9821070112840842305609 : Int) * 19645948597950000000000 = (9821070112840842305609 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082E0AtanMagnitude = q11EdgeS005G018082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082E0AtanIndex_exact : atIdx q11EdgeS005G018082E0AtanReduced = q11EdgeS005G018082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G018082E0AtanReduced = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 19645948597950000000000 ≤ (9821070112840842305609 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 19645948597950000000000 ≤ (9821070112840842305609 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9821070112840842305609 : Int) * 8 < (5 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G018082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G018082E0AtanIndex]
theorem q11EdgeS005G018082E0AtanRatio_exact : (q11EdgeS005G018082E0AtanReduced - (q11EdgeS005G018082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082E0AtanReduced * ((q11EdgeS005G018082E0AtanIndex : Rat) / 4)) = q11EdgeS005G018082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G018082E0AtanReduced = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G018082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9821070112840842305609 : Int) * 2 - (1 : Int) * 19645948597950000000000) * (19645948597950000000000 : Int) = (-1904186134157694391 : Int) * 19645948597950000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082E0AtanReduced - ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1904186134157694391) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39291897195900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9821070112840842305609 : Int) * (1 : Int) * (39291897195900000000000 : Int) = (9821070112840842305609 : Int) * 19645948597950000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082E0AtanReduced * ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (9821070112840842305609) (39291897195900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39291897195900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39291897195900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 39291897195900000000000 + (9821070112840842305609 : Int) * 1) * (39291897195900000000000 : Int) = (49112967308740842305609 : Int) * 1 * 39291897195900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082E0AtanReduced * ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (49112967308740842305609) (39291897195900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39291897195900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49112967308740842305609 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49112967308740842305609 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1904186134157694391 : Int) * 39291897195900000000000 * (49112967308740842305609 : Int) = (-3808372268315388782 : Int) * 19645948597950000000000 * (49112967308740842305609 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082E0AtanReduced - ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082E0AtanReduced * ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3808372268315388782) (49112967308740842305609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082E0AtanRatio = N3.frac (-3808372268315388782) (49112967308740842305609) := by simp only [q11EdgeS005G018082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (49112967308740842305609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (49112967308740842305609 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3808372268315388782 : Int) * 49112967308740842305609 = (-3808372268315388782 : Int) * 49112967308740842305609 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082E0AtanReduced - ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082E0AtanReduced * ((q11EdgeS005G018082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082E0AtanDown_exact : rdn q11EdgeS005G018082E0AtanRatio = q11EdgeS005G018082E0AtanDown := by
  have hBridge1 : q11EdgeS005G018082E0AtanRatio = N3.frac (-3808372268315388782) (49112967308740842305609) := by simp only [q11EdgeS005G018082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (49112967308740842305609 : Nat) := by decide +kernel
  have hInt3 : (-85259553 : Int) * 49112967308740842305609 ≤ (-3808372268315388782 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3808372268315388782 : Int) * 1099511627776 < ((-85259553 : Int)+1) * 49112967308740842305609 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082E0AtanRatio) = N3.frac (-85259553) 1099511627776 := root129_rdn_cert (-85259553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85259553 : Int) * 1099511627776 = (-85259553 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082E0AtanRatio) = q11EdgeS005G018082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082E0AtanUp_exact : rup q11EdgeS005G018082E0AtanRatio = q11EdgeS005G018082E0AtanUp := by
  have hBridge1 : q11EdgeS005G018082E0AtanRatio = N3.frac (-3808372268315388782) (49112967308740842305609) := by simp only [q11EdgeS005G018082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (49112967308740842305609 : Nat) := by decide +kernel
  have hInt3 : ((-85259552 : Int)-1) * 49112967308740842305609 < (-3808372268315388782 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3808372268315388782 : Int) * 1099511627776 ≤ (-85259552 : Int) * 49112967308740842305609 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082E0AtanRatio) = N3.frac (-85259552) 1099511627776 := root129_rup_cert (-85259552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082E0AtanUp = N3.frac (-2664361) (34359738368) := by simp only [q11EdgeS005G018082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85259552 : Int) * 34359738368 = (-2664361 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082E0AtanRatio) = q11EdgeS005G018082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082E0AtanH0 : Rat := ((994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G018082E0AtanH1 : Rat := ((822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G018082E0AtanH2 : Rat := ((136047223403619165573881718255780668288740380343894354775890133513440556957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G018082E0AtanH3 : Rat := ((16076517935454453346725404109975338921622314678151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G018082E0AtanH4 : Rat := ((13298183950338198521929655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082E0AtanP1 : Rat := ((7269191377759809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082E0AtanP2 : Rat := ((52841143286497550191511295716481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082E0AtanP3 : Rat := ((384112383169178608623129026533802728071380712129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082E0AtanP4 : Rat := ((2792186423824165119719497791877254032437178630105433819135023361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082E0AtanP5 : Rat := ((20296937477160616826988561082933627552779281701303152376662268979157921061898049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082E0AtanP6 : Rat := ((147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082E0AtanH6_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 6 0 = q11EdgeS005G018082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082E0AtanH5_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 5 1 = q11EdgeS005G018082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7269191377759809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH6)) = q11EdgeS005G018082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E0AtanDown ^ 2) 5 0 q11EdgeS005G018082E0AtanH6 q11EdgeS005G018082E0AtanH5 q11EdgeS005G018082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1f8f5e70b6ae4fc : q11EdgeS005G018082E0AtanH4 = N3.frac (13298183950338198521929655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanH4_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 4 2 = q11EdgeS005G018082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH4 = N3.frac (13298183950338198521929655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1f8f5e70b6ae4fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7269191377759809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7269191377759809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH5) = N3.frac (-7269191377759809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7269191377759809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298183950338198521929655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH5)) = N3.frac (13298183950338198521929655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298183950338198521929655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298183950338198521929655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH5)) = q11EdgeS005G018082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E0AtanDown ^ 2) 4 1 q11EdgeS005G018082E0AtanH5 q11EdgeS005G018082E0AtanH4 q11EdgeS005G018082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_267935b96f0d284b : q11EdgeS005G018082E0AtanH3 = N3.frac (16076517935454453346725404109975338921622314678151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanH3_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 3 3 = q11EdgeS005G018082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH3 = N3.frac (16076517935454453346725404109975338921622314678151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_267935b96f0d284b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E0AtanH4 = N3.frac (13298183950338198521929655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1f8f5e70b6ae4fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7269191377759809 : Int) * (13298183950338198521929655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10740782679073589864271967756370420470655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH4) = N3.frac (-10740782679073589864271967756370420470655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10740782679073589864271967756370420470655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076517935454453346725404109975338921622314678151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH4)) = N3.frac (16076517935454453346725404109975338921622314678151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076517935454453346725404109975338921622314678151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076517935454453346725404109975338921622314678151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH4)) = q11EdgeS005G018082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E0AtanDown ^ 2) 3 2 q11EdgeS005G018082E0AtanH4 q11EdgeS005G018082E0AtanH3 q11EdgeS005G018082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_600c45323a201a22 : q11EdgeS005G018082E0AtanH2 = N3.frac (136047223403619165573881718255780668288740380343894354775890133513440556957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanH2_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 2 4 = q11EdgeS005G018082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH2 = N3.frac (136047223403619165573881718255780668288740380343894354775890133513440556957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_600c45323a201a22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E0AtanH3 = N3.frac (16076517935454453346725404109975338921622314678151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_267935b96f0d284b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7269191377759809 : Int) * (16076517935454453346725404109975338921622314678151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-116863285560806437860284811485995175943105660999894708797218233159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH3) = N3.frac (-116863285560806437860284811485995175943105660999894708797218233159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-116863285560806437860284811485995175943105660999894708797218233159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047223403619165573881718255780668288740380343894354775890133513440556957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH3)) = N3.frac (136047223403619165573881718255780668288740380343894354775890133513440556957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047223403619165573881718255780668288740380343894354775890133513440556957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047223403619165573881718255780668288740380343894354775890133513440556957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH3)) = q11EdgeS005G018082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E0AtanDown ^ 2) 2 3 q11EdgeS005G018082E0AtanH3 q11EdgeS005G018082E0AtanH2 q11EdgeS005G018082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2264b283873df2bf : q11EdgeS005G018082E0AtanH1 = N3.frac (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanH1_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 1 5 = q11EdgeS005G018082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH1 = N3.frac (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2264b283873df2bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E0AtanH2 = N3.frac (136047223403619165573881718255780668288740380343894354775890133513440556957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_600c45323a201a22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7269191377759809 : Int) * (136047223403619165573881718255780668288740380343894354775890133513440556957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-988953303333750933748676717338389808794015372779336677984593351843195116688615515929941213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH2) = N3.frac (-988953303333750933748676717338389808794015372779336677984593351843195116688615515929941213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-988953303333750933748676717338389808794015372779336677984593351843195116688615515929941213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH2)) = N3.frac (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH2)) = q11EdgeS005G018082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E0AtanDown ^ 2) 1 4 q11EdgeS005G018082E0AtanH2 q11EdgeS005G018082E0AtanH1 q11EdgeS005G018082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad00f8f99220e6e0 : q11EdgeS005G018082E0AtanH0 = N3.frac (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanH0_exact : hsum (-q11EdgeS005G018082E0AtanDown ^ 2) 0 6 = q11EdgeS005G018082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge8 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (-7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E0AtanH0 = N3.frac (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad00f8f99220e6e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E0AtanH1 = N3.frac (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2264b283873df2bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7269191377759809 : Int) * (822355005862690471720830555629247412106871814725265198091600985057774538895961261692993855680758121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1992618639358228919234216270295325546909646948330249856226750587201153925936145106082917595771413788828954588052963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH1) = N3.frac (-1992618639358228919234216270295325546909646948330249856226750587201153925936145106082917595771413788828954588052963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1992618639358228919234216270295325546909646948330249856226750587201153925936145106082917595771413788828954588052963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH1)) = N3.frac (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082E0AtanDown ^ 2)) * q11EdgeS005G018082E0AtanH1)) = q11EdgeS005G018082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E0AtanDown ^ 2) 0 5 q11EdgeS005G018082E0AtanH1 q11EdgeS005G018082E0AtanH0 q11EdgeS005G018082E0AtanH1_exact hBridge33
theorem q11EdgeS005G018082E0AtanP0_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b787e6ad8542b923 : q11EdgeS005G018082E0AtanP1 = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanP1_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP1 = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b787e6ad8542b923
  have hBridge2 : q11EdgeS005G018082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge10 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7269191377759809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E0AtanP0 * (q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7269191377759809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7269191377759809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E0AtanP0 * (q11EdgeS005G018082E0AtanDown ^ 2)) = q11EdgeS005G018082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0AtanDown ^ 2) 0 q11EdgeS005G018082E0AtanP0 q11EdgeS005G018082E0AtanP1 q11EdgeS005G018082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07dc67832537612c : q11EdgeS005G018082E0AtanP2 = N3.frac (52841143286497550191511295716481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanP2_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP2 = N3.frac (52841143286497550191511295716481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07dc67832537612c
  have hBridge2 : q11EdgeS005G018082E0AtanP1 = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b787e6ad8542b923
  have hBridge3 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge10 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7269191377759809 : Int) * (7269191377759809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52841143286497550191511295716481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E0AtanP1 * (q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (52841143286497550191511295716481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52841143286497550191511295716481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52841143286497550191511295716481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E0AtanP1 * (q11EdgeS005G018082E0AtanDown ^ 2)) = q11EdgeS005G018082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0AtanDown ^ 2) 1 q11EdgeS005G018082E0AtanP1 q11EdgeS005G018082E0AtanP2 q11EdgeS005G018082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47699df67cac7e3b : q11EdgeS005G018082E0AtanP3 = N3.frac (384112383169178608623129026533802728071380712129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanP3_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP3 = N3.frac (384112383169178608623129026533802728071380712129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47699df67cac7e3b
  have hBridge2 : q11EdgeS005G018082E0AtanP2 = N3.frac (52841143286497550191511295716481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07dc67832537612c
  have hBridge3 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge10 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52841143286497550191511295716481 : Int) * (7269191377759809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (384112383169178608623129026533802728071380712129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E0AtanP2 * (q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (384112383169178608623129026533802728071380712129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384112383169178608623129026533802728071380712129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (384112383169178608623129026533802728071380712129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E0AtanP2 * (q11EdgeS005G018082E0AtanDown ^ 2)) = q11EdgeS005G018082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0AtanDown ^ 2) 2 q11EdgeS005G018082E0AtanP2 q11EdgeS005G018082E0AtanP3 q11EdgeS005G018082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_abf8d24c3380031d : q11EdgeS005G018082E0AtanP4 = N3.frac (2792186423824165119719497791877254032437178630105433819135023361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanP4_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP4 = N3.frac (2792186423824165119719497791877254032437178630105433819135023361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abf8d24c3380031d
  have hBridge2 : q11EdgeS005G018082E0AtanP3 = N3.frac (384112383169178608623129026533802728071380712129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_47699df67cac7e3b
  have hBridge3 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge10 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384112383169178608623129026533802728071380712129 : Int) * (7269191377759809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2792186423824165119719497791877254032437178630105433819135023361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E0AtanP3 * (q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (2792186423824165119719497791877254032437178630105433819135023361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2792186423824165119719497791877254032437178630105433819135023361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2792186423824165119719497791877254032437178630105433819135023361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E0AtanP3 * (q11EdgeS005G018082E0AtanDown ^ 2)) = q11EdgeS005G018082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0AtanDown ^ 2) 3 q11EdgeS005G018082E0AtanP3 q11EdgeS005G018082E0AtanP4 q11EdgeS005G018082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7af9bddfbf03fb3b : q11EdgeS005G018082E0AtanP5 = N3.frac (20296937477160616826988561082933627552779281701303152376662268979157921061898049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanP5_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP5 = N3.frac (20296937477160616826988561082933627552779281701303152376662268979157921061898049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7af9bddfbf03fb3b
  have hBridge2 : q11EdgeS005G018082E0AtanP4 = N3.frac (2792186423824165119719497791877254032437178630105433819135023361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abf8d24c3380031d
  have hBridge3 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge10 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2792186423824165119719497791877254032437178630105433819135023361 : Int) * (7269191377759809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20296937477160616826988561082933627552779281701303152376662268979157921061898049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E0AtanP4 * (q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (20296937477160616826988561082933627552779281701303152376662268979157921061898049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20296937477160616826988561082933627552779281701303152376662268979157921061898049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20296937477160616826988561082933627552779281701303152376662268979157921061898049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E0AtanP4 * (q11EdgeS005G018082E0AtanDown ^ 2)) = q11EdgeS005G018082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0AtanDown ^ 2) 4 q11EdgeS005G018082E0AtanP4 q11EdgeS005G018082E0AtanP5 q11EdgeS005G018082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_37cc21c26c3e5892 : q11EdgeS005G018082E0AtanP6 = N3.frac (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanP6_exact : (q11EdgeS005G018082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G018082E0AtanP6 = N3.frac (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_37cc21c26c3e5892
  have hBridge2 : q11EdgeS005G018082E0AtanP5 = N3.frac (20296937477160616826988561082933627552779281701303152376662268979157921061898049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7af9bddfbf03fb3b
  have hBridge3 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85259553 : Int) * (-85259553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7269191377759809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E0AtanDown ^ 2) = (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanDown) := pow_two q11EdgeS005G018082E0AtanDown
  have hBridge10 : (q11EdgeS005G018082E0AtanDown ^ 2) = N3.frac (7269191377759809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20296937477160616826988561082933627552779281701303152376662268979157921061898049 : Int) * (7269191377759809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E0AtanP5 * (q11EdgeS005G018082E0AtanDown ^ 2)) = N3.frac (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E0AtanP5 * (q11EdgeS005G018082E0AtanDown ^ 2)) = q11EdgeS005G018082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E0AtanDown ^ 2) 5 q11EdgeS005G018082E0AtanP5 q11EdgeS005G018082E0AtanP6 q11EdgeS005G018082E0AtanP5_exact hBridge19
def q11EdgeS005G018082E0AtanSeries : QI := ⟨((-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513 : Rat) / (5005 * 2 ^ 520)), ((-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G018082E0AtanShifted : QI := ⟨((759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Rat) / (477313995361328125 * 2 ^ 520)), ((151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G018082E0AtanPositive : QI := ⟨((759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Rat) / (477313995361328125 * 2 ^ 520)), ((151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G018082E0AtanValue : QI := ⟨((254850338867 : Rat) / 549755813888), ((63712584717 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5f3a1571da61ca8a : q11EdgeS005G018082E0AtanSeries.lo = N3.frac (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03ac2965a538b2a8 : q11EdgeS005G018082E0AtanSeries.hi = N3.frac (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanSeries_exact : atser q11EdgeS005G018082E0AtanRatio = q11EdgeS005G018082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082E0AtanRatio q11EdgeS005G018082E0AtanDown q11EdgeS005G018082E0AtanUp q11EdgeS005G018082E0AtanH0 q11EdgeS005G018082E0AtanP6 q11EdgeS005G018082E0AtanSeries
    q11EdgeS005G018082E0AtanDown_exact q11EdgeS005G018082E0AtanUp_exact q11EdgeS005G018082E0AtanH0_exact q11EdgeS005G018082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E0AtanDown = N3.frac (-85259553) (1099511627776) := by simp only [q11EdgeS005G018082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082E0AtanUp = N3.frac (-2664361) (34359738368) := by simp only [q11EdgeS005G018082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082E0AtanH0 = N3.frac (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad00f8f99220e6e0
  have hBridge7 : q11EdgeS005G018082E0AtanP6 = N3.frac (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_37cc21c26c3e5892
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-85259553 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-85259553 : Int) * (994166201070841167659299961986943301321611183329604104109553996041398747275329933996268354929935469331408932380553196896797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-84762165911008039288629971051923777707024878730483097583346036731853426687454598100041343609371644434041134434973191460141899351741 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanH0) = N3.frac (-84762165911008039288629971051923777707024878730483097583346036731853426687454598100041343609371644434041134434973191460141899351741) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082E0AtanDown) = N3.frac (85259553) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-85259553) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (85259553 : Int) * (147542322903905886050330280212396258877855483544616438169535868608708734435180981888043167712641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) = N3.frac (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) / (13 : Rat)) = N3.frac (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-84762165911008039288629971051923777707024878730483097583346036731853426687454598100041343609371644434041134434973191460141899351741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanH0) - (((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) / (13 : Rat))) = N3.frac (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-84762165911008039288629971051923777707024878730483097583346036731853426687454598100041343609371644434041134434973191460141899351741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12579392499368677798720095193273650090798240125612853074786766375045238605139237989875656523883804109473 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1332125221651595476206166014450740776446186869971810955233572553335910361174454306677753587099426188780815704588007882215454591174174119044480643446555534303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanH0) + (((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) / (13 : Rat))) = N3.frac (-1332125221651595476206166014450740776446186869971810955233572553335910361174454306677753587099426188780815704588007882215454591174174119044480643446555534303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-2664361 : Int) * 1099511627776 - (-85259553 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082E0AtanUp - q11EdgeS005G018082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1332125221651595476206166014450740776446186869971810955233572553335910361174454306677753587099426188780815704588007882215454591174174119044480643446555534303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanH0) + (((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G018082E0AtanUp - q11EdgeS005G018082E0AtanDown)) = N3.frac (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082E0AtanSeries.lo = N3.frac (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f3a1571da61ca8a
  have hBridge53 : q11EdgeS005G018082E0AtanSeries.hi = N3.frac (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03ac2965a538b2a8
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanH0) - (((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) / (13 : Rat))) = q11EdgeS005G018082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082E0AtanDown * q11EdgeS005G018082E0AtanH0) + (((-q11EdgeS005G018082E0AtanDown) * q11EdgeS005G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G018082E0AtanUp - q11EdgeS005G018082E0AtanDown)) = q11EdgeS005G018082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d546867710d14ca3 : q11EdgeS005G018082E0AtanShifted.lo = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf37f8ab0e010e00 : q11EdgeS005G018082E0AtanShifted.hi = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanShifted_exact : atanS q11EdgeS005G018082E0AtanReduced = q11EdgeS005G018082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082E0AtanReduced q11EdgeS005G018082E0AtanRatio q11EdgeS005G018082E0AtanIndex q11EdgeS005G018082E0AtanSeries q11EdgeS005G018082E0AtanShifted
    q11EdgeS005G018082E0AtanIndex_exact q11EdgeS005G018082E0AtanRatio_exact q11EdgeS005G018082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082E0AtanSeries.lo = N3.frac (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f3a1571da61ca8a
  have hBridge9 : q11EdgeS005G018082E0AtanSeries.hi = N3.frac (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03ac2965a538b2a8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1332125221651595476206166014450740776446186869971820641365797067217815375647753127388323501744322910677683290398116667049180548387426323300004033975719828513 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G018082E0AtanSeries.lo) = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1332125206027243981874624896385846641331389509700077251195391943285829778249468753884826658397294142948038388933074091952814443582457000769642775488573203423 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G018082E0AtanSeries.hi) = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082E0AtanShifted.lo = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d546867710d14ca3
  have hBridge21 : q11EdgeS005G018082E0AtanShifted.hi = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf37f8ab0e010e00
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G018082E0AtanSeries.lo) = q11EdgeS005G018082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G018082E0AtanSeries.hi) = q11EdgeS005G018082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b6cb2719bdafe3c5 : q11EdgeS005G018082E0AtanPositive.lo = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62cc758e7cfbd248 : q11EdgeS005G018082E0AtanPositive.hi = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E0AtanPositive_exact : atanP q11EdgeS005G018082E0AtanMagnitude = q11EdgeS005G018082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082E0AtanMagnitude q11EdgeS005G018082E0AtanReduced q11EdgeS005G018082E0AtanShifted q11EdgeS005G018082E0AtanPositive
    q11EdgeS005G018082E0AtanReduced_exact q11EdgeS005G018082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E0AtanMagnitude = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9821070112840842305609 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082E0AtanShifted.lo = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d546867710d14ca3
  have hBridge10 : q11EdgeS005G018082E0AtanShifted.hi = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf37f8ab0e010e00
  have hBridge11 : q11EdgeS005G018082E0AtanPositive.lo = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cb2719bdafe3c5
  have hBridge12 : q11EdgeS005G018082E0AtanPositive.hi = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62cc758e7cfbd248
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082E0AtanShifted.lo = q11EdgeS005G018082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082E0AtanShifted.hi = q11EdgeS005G018082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082E0AtanValue_exact : atanI q11EdgeS005G018082E0AtanArgument = q11EdgeS005G018082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082E0AtanArgument q11EdgeS005G018082E0AtanMagnitude q11EdgeS005G018082E0AtanPositive q11EdgeS005G018082E0AtanValue
    q11EdgeS005G018082E0AtanMagnitude_exact q11EdgeS005G018082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E0AtanArgument = N3.frac (9821070112840842305609) (19645948597950000000000) := by simp only [q11EdgeS005G018082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 19645948597950000000000 ≤ (9821070112840842305609 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082E0AtanPositive.lo = N3.frac (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cb2719bdafe3c5
  have hBridge10 : q11EdgeS005G018082E0AtanPositive.hi = N3.frac (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62cc758e7cfbd248
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (509700677734 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159915009985791403669200945122512583865180716565108504096299115497933238315795605071135420873735995855576175882983242196716277013210505292017865280563718347154686316518572032 rfl
  have hInt13 : (759481672841696475558154834161297827817539751189916727589382375591308869381870619972455117054844348898398762856215105058100726959174449436935592372520732830331901559790962607 : Int) * 1099511627776 < ((509700677734 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1478416989266227602272400498139700791819248627479445423040088214234181726784744009647941260335379034798442609522860573343396959888005133931173062777918969652845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS005G018082E0AtanPositive.lo) = N3.frac (509700677734) 1099511627776 := root129_rdn_cert (509700677734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((509700677736 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31983002357431297400859355359970440468529773704222715090241955727422229602423205650773577331090573827483227600478495549092471550697412899077736154519444765114619584822902783 rfl
  have hInt17 : (151896334568637305966571585295061341399438908110564311130600534546715993835335762048005796182037436350689700355709198620089670731420425893737984010878361454185714847667545309 : Int) * 1099511627776 ≤ (509700677736 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295683397492972503787460933292472234668356095104688070337035510219000763417684717293041758910732432303320529480690267558930175829545714945560449457177092834885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS005G018082E0AtanPositive.hi) = N3.frac (509700677736) 1099511627776 := root129_rup_cert (509700677736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082E0AtanValue.lo = N3.frac (254850338867) (549755813888) := by simp only [q11EdgeS005G018082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082E0AtanValue.hi = N3.frac (63712584717) (137438953472) := by simp only [q11EdgeS005G018082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (509700677734 : Int) * 549755813888 = (254850338867 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082E0AtanPositive.lo) = q11EdgeS005G018082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (509700677736 : Int) * 137438953472 = (63712584717 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082E0AtanPositive.hi) = q11EdgeS005G018082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082E0 : EV := ⟨⟨((19217844585 : Rat) / 1099511627776), ((19217844589 : Rat) / 1099511627776)⟩, ⟨((118500483889 : Rat) / 1099511627776), ((237000967781 : Rat) / 2199023255552)⟩, ⟨((254850338867 : Rat) / 549755813888), ((63712584717 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G018082E0AtU_exact : edge q11EdgeS005G018082E0U q11EdgeS005G018082Y = q11EdgeS005G018082E0 := by
  refine q11Edge082_exact q11EdgeS005G018082E0U q11EdgeS005G018082Y q11EdgeS005G018082E0LogArgument q11EdgeS005G018082E0AtanArgument q11EdgeS005G018082E0LogValue q11EdgeS005G018082E0AtanValue q11EdgeS005G018082E0
    q11EdgeS005G018082E0LogArgument_exact q11EdgeS005G018082E0AtanArgument_exact q11EdgeS005G018082E0LogValue_exact q11EdgeS005G018082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E0U = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (9821070112840842305609 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082E0LogValue.lo = N3.frac (118500483889) (549755813888) := by simp only [q11EdgeS005G018082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082E0LogValue.hi = N3.frac (237000967781) (1099511627776) := by simp only [q11EdgeS005G018082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (118500483889 : Int) * (1099511627776 : Int) = (118500483889 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) = N3.frac (118500483889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (237000967781 : Int) * (2199023255552 : Int) = (237000967781 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) = N3.frac (237000967781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082E0AtanValue.lo = N3.frac (254850338867) (549755813888) := by simp only [q11EdgeS005G018082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082E0AtanValue.hi = N3.frac (63712584717) (137438953472) := by simp only [q11EdgeS005G018082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((118500483889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-981011143887 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) - (1 : Rat)) = N3.frac (-981011143887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9821070112840842305609 : Int) * (-981011143887 : Int) * (21682265989272633002296428462080000 : Int) = (-9634579225592422877398067526162183 : Int) * 19719906039674818205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) - (1 : Rat))) = N3.frac (-9634579225592422877398067526162183) (21682265989272633002296428462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (254850338867 : Int) * (16939270304119244533044084736 : Int) = (7823088527423782877379140625 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.lo) = N3.frac (7823088527423782877379140625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9634579225592422877398067526162183 : Int) * 16939270304119244533044084736 + (7823088527423782877379140625 : Int) * 21682265989272633002296428462080000) * (21682265989272633002296428462080000 : Int) = (378974089510019205647232473837817 : Int) * 21682265989272633002296428462080000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.lo)) = N3.frac (378974089510019205647232473837817) (21682265989272633002296428462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((237000967781 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1962022287771 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1962022287771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9821070112840842305609 : Int) * (-1962022287771 : Int) * (43364531978545266004592856924160000 : Int) = (-19269158451155382544457612525407539 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) - (1 : Rat))) = N3.frac (-19269158451155382544457612525407539) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (63712584717 : Int) * (4234817576029811133261021184 : Int) = (1955772131863619918015859375 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.hi) = N3.frac (1955772131863619918015859375) (4234817576029811133261021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-19269158451155382544457612525407539 : Int) * 4234817576029811133261021184 + (1955772131863619918015859375 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (757948179128085416024787474592461 : Int) * 43364531978545266004592856924160000 * 4234817576029811133261021184 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.hi)) = N3.frac (757948179128085416024787474592461) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21682265989272633002296428462080000 : Nat) := by decide +kernel
  have hInt79 : (19217844585 : Int) * 21682265989272633002296428462080000 ≤ (378974089510019205647232473837817 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (378974089510019205647232473837817 : Int) * 1099511627776 < ((19217844585 : Int)+1) * 21682265989272633002296428462080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.lo))) = N3.frac (19217844585) 1099511627776 := root129_rdn_cert (19217844585 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((19217844589 : Int)-1) * 43364531978545266004592856924160000 < (757948179128085416024787474592461 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (757948179128085416024787474592461 : Int) * 1099511627776 ≤ (19217844589 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.hi))) = N3.frac (19217844589) 1099511627776 := root129_rup_cert (19217844589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082E0.g.lo = N3.frac (19217844585) (1099511627776) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19217844585 : Int) * 1099511627776 = (19217844585 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.lo))) = q11EdgeS005G018082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082E0.g.hi = N3.frac (19217844589) (1099511627776) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19217844589 : Int) * 1099511627776 = (19217844589 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E0AtanValue.hi))) = q11EdgeS005G018082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082E0.l.lo = N3.frac (118500483889) (1099511627776) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (118500483889 : Int) * 1099511627776 = (118500483889 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.lo) = q11EdgeS005G018082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082E0.l.hi = N3.frac (237000967781) (2199023255552) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (237000967781 : Int) * 2199023255552 = (237000967781 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E0LogValue.hi) = q11EdgeS005G018082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082E0.a.lo = N3.frac (254850338867) (549755813888) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (254850338867 : Int) * 549755813888 = (254850338867 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082E0AtanValue.lo = q11EdgeS005G018082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082E0.a.hi = N3.frac (63712584717) (137438953472) := by simp only [q11EdgeS005G018082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (63712584717 : Int) * 137438953472 = (63712584717 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082E0AtanValue.hi = q11EdgeS005G018082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082E0_exact : edge (q11EdgeS005G018082X) q11EdgeS005G018082Y = q11EdgeS005G018082E0 := by
  rw [q11EdgeS005G018082E0U_exact]
  exact q11EdgeS005G018082E0AtU_exact

end Li2Lean.P0.Q11Data
end
