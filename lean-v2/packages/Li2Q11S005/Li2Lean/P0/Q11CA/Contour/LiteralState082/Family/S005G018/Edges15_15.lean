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

def q11EdgeS005G018082E2U : Rat := ((-29618741966508794104391 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082E2LogArgument : Rat := ((1263233171991922798484019564586075039805480881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082E2AtanArgument : Rat := ((-29618741966508794104391 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082E2U_exact : q11EdgeS005G018082X - 2 = q11EdgeS005G018082E2U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 1 - (2 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (-29618741966508794104391 : Int) * 19719906039674818205000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - (2 : Rat)) = N3.frac (-29618741966508794104391) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082E2U = N3.frac (-29618741966508794104391) (19719906039674818205000) := by simp only [q11EdgeS005G018082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-29618741966508794104391 : Int) * 19719906039674818205000 = (-29618741966508794104391 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - (2 : Rat)) = q11EdgeS005G018082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082E2LogArgument_exact : q11EdgeS005G018082E2U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082E2LogArgument := by
  have hBridge1 : q11EdgeS005G018082E2U = N3.frac (-29618741966508794104391) (19719906039674818205000) := by simp only [q11EdgeS005G018082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29618741966508794104391 : Int) * (-29618741966508794104391 : Int) * (388874694213603372713468659599799422025000000 : Int) = (877269875678629227739817064586075039805480881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2U * q11EdgeS005G018082E2U) = N3.frac (877269875678629227739817064586075039805480881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2U ^ 2) = (q11EdgeS005G018082E2U * q11EdgeS005G018082E2U) := pow_two q11EdgeS005G018082E2U
  have hBridge8 : (q11EdgeS005G018082E2U ^ 2) = N3.frac (877269875678629227739817064586075039805480881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((877269875678629227739817064586075039805480881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (1263233171991922798484019564586075039805480881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082E2U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (1263233171991922798484019564586075039805480881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082E2LogArgument = N3.frac (1263233171991922798484019564586075039805480881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1263233171991922798484019564586075039805480881 : Int) * 388874694213603372713468659599799422025000000 = (1263233171991922798484019564586075039805480881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082E2U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082E2AtanArgument_exact : q11EdgeS005G018082E2U / q11EdgeS005G018082Y = q11EdgeS005G018082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G018082E2U = N3.frac (-29618741966508794104391) (19719906039674818205000) := by simp only [q11EdgeS005G018082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29618741966508794104391 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (-29618741966508794104391 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2U / q11EdgeS005G018082Y) = N3.frac (-29618741966508794104391) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082E2AtanArgument = N3.frac (-29618741966508794104391) (19645948597950000000000) := by simp only [q11EdgeS005G018082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-29618741966508794104391 : Int) * 19645948597950000000000 = (-29618741966508794104391 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082E2U / q11EdgeS005G018082Y) = q11EdgeS005G018082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082E2LogK : Int := 2
def q11EdgeS005G018082E2LogDown : Rat := ((892922310107 : Rat) / 1099511627776)
def q11EdgeS005G018082E2LogUp : Rat := ((223230577527 : Rat) / 274877906944)
def q11EdgeS005G018082E2LogY : Rat := ((-206589317669 : Rat) / 1992433937883)
theorem q11EdgeS005G018082E2LogK_exact : logRed q11EdgeS005G018082E2LogArgument = q11EdgeS005G018082E2LogK := by
  have hBridge1 : q11EdgeS005G018082E2LogArgument = N3.frac (1263233171991922798484019564586075039805480881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-74975190733361094266744862216038500644818479 : Int) * 1263233171991922798484019564586075039805480881 + (243551841814576025781580058043691358575776542 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082E2LogArgument.num = (1263233171991922798484019564586075039805480881 : Int) ∧ q11EdgeS005G018082E2LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (-74975190733361094266744862216038500644818479) (243551841814576025781580058043691358575776542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1263233171991922798484019564586075039805480881 := by decide +kernel
  have hInt6 : (1263233171991922798484019564586075039805480881 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1263233171991922798484019564586075039805480881 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (777749388427206745426937319199598844050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1263233171991922798484019564586075039805480881 : Int) * 1 * (777749388427206745426937319199598844050000000 : Int) = (1263233171991922798484019564586075039805480881 : Int) * 388874694213603372713468659599799422025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082E2LogArgument / pow2z (1 : Int)) = N3.frac (1263233171991922798484019564586075039805480881) (777749388427206745426937319199598844050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (777749388427206745426937319199598844050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 777749388427206745426937319199598844050000000 < (1263233171991922798484019564586075039805480881 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G018082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1263233171991922798484019564586075039805480881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G018082E2LogArgument (1) he hBridge42
theorem q11EdgeS005G018082E2LogDown_exact : rdn (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK) = q11EdgeS005G018082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G018082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G018082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogArgument = N3.frac (1263233171991922798484019564586075039805480881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1555498776854413490853874638399197688100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1263233171991922798484019564586075039805480881 : Int) * 1 * (1555498776854413490853874638399197688100000000 : Int) = (1263233171991922798484019564586075039805480881 : Int) * 388874694213603372713468659599799422025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK) = N3.frac (1263233171991922798484019564586075039805480881) (1555498776854413490853874638399197688100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1555498776854413490853874638399197688100000000 : Nat) := by decide +kernel
  have hInt17 : (892922310107 : Int) * 1555498776854413490853874638399197688100000000 ≤ (1263233171991922798484019564586075039805480881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1263233171991922798484019564586075039805480881 : Int) * 1099511627776 < ((892922310107 : Int)+1) * 1555498776854413490853874638399197688100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK)) = N3.frac (892922310107) 1099511627776 := root129_rdn_cert (892922310107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082E2LogDown = N3.frac (892922310107) (1099511627776) := by simp only [q11EdgeS005G018082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (892922310107 : Int) * 1099511627776 = (892922310107 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK)) = q11EdgeS005G018082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082E2LogUp_exact : rup (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK) = q11EdgeS005G018082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G018082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G018082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogArgument = N3.frac (1263233171991922798484019564586075039805480881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1555498776854413490853874638399197688100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1263233171991922798484019564586075039805480881 : Int) * 1 * (1555498776854413490853874638399197688100000000 : Int) = (1263233171991922798484019564586075039805480881 : Int) * 388874694213603372713468659599799422025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK) = N3.frac (1263233171991922798484019564586075039805480881) (1555498776854413490853874638399197688100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1555498776854413490853874638399197688100000000 : Nat) := by decide +kernel
  have hInt17 : ((892922310108 : Int)-1) * 1555498776854413490853874638399197688100000000 < (1263233171991922798484019564586075039805480881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1263233171991922798484019564586075039805480881 : Int) * 1099511627776 ≤ (892922310108 : Int) * 1555498776854413490853874638399197688100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK)) = N3.frac (892922310108) 1099511627776 := root129_rup_cert (892922310108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082E2LogUp = N3.frac (223230577527) (274877906944) := by simp only [q11EdgeS005G018082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (892922310108 : Int) * 274877906944 = (223230577527 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082E2LogArgument / pow2z q11EdgeS005G018082E2LogK)) = q11EdgeS005G018082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082E2LogY_exact : logCoordinate q11EdgeS005G018082E2LogDown = q11EdgeS005G018082E2LogY := by
  have hBridge1 : q11EdgeS005G018082E2LogDown = N3.frac (892922310107) (1099511627776) := by simp only [q11EdgeS005G018082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((892922310107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-206589317669 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082E2LogDown - (1 : Rat)) = N3.frac (-206589317669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((892922310107 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1992433937883 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082E2LogDown + (1 : Rat)) = N3.frac (1992433937883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-206589317669 : Int) * 1099511627776 * (1992433937883 : Int) = (-206589317669 : Int) * 1099511627776 * (1992433937883 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082E2LogDown - (1 : Rat)) / (q11EdgeS005G018082E2LogDown + (1 : Rat))) = N3.frac (-206589317669) (1992433937883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082E2LogDown = ((q11EdgeS005G018082E2LogDown - (1 : Rat)) / (q11EdgeS005G018082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082E2LogDown = N3.frac (-206589317669) (1992433937883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-206589317669 : Int) * 1992433937883 = (-206589317669 : Int) * 1992433937883 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082E2LogDown = q11EdgeS005G018082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082E2LogH0 : Rat := ((6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116 : Rat) / 6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855)
def q11EdgeS005G018082E2LogH1 : Rat := ((509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701 : Rat) / 1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695)
def q11EdgeS005G018082E2LogH2 : Rat := ((77055563428470940477287215202069777200011247464907059284384291071663036576 : Rat) / 382317135697784616465862074314936332593285486298960479606574686756655035255)
def q11EdgeS005G018082E2LogH3 : Rat := ((19423790745053050476657938095067881139057422534735 : Rat) / 134829193966683474012856085696635724497246254086613)
def q11EdgeS005G018082E2LogH4 : Rat := ((543849818280025040593588 : Rat) / 4851969218345282369748731)
def q11EdgeS005G018082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082E2LogP1 : Rat := ((42679146174942995593561 : Rat) / 3969792996827958302521689)
def q11EdgeS005G018082E2LogP2 : Rat := ((1821509518222151331834944865060703462704660721 : Rat) / 15759256437664302157346815211295084681496315412721)
def q11EdgeS005G018082E2LogP3 : Rat := ((77740470987253188745445300277778528976349799414744621017040517217481 : Rat) / 62560985841455664512595612160625945333446715939829896662894039651089005769)
def q11EdgeS005G018082E2LogP4 : Rat := ((3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841 : Rat) / 248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841)
def q11EdgeS005G018082E2LogP5 : Rat := ((141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801 : Rat) / 985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449)
def q11EdgeS005G018082E2LogP6 : Rat := ((6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361 : Rat) / 3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361)
theorem q11EdgeS005G018082E2LogH6_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 6 0 = q11EdgeS005G018082E2LogH6 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082E2LogH5_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 5 1 = q11EdgeS005G018082E2LogH5 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42679146174942995593561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3969792996827958302521689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH6)) = q11EdgeS005G018082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 5 0 q11EdgeS005G018082E2LogH6 q11EdgeS005G018082E2LogH5 q11EdgeS005G018082E2LogH6_exact hBridge32
theorem q11EdgeS005G018082E2LogH4_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 4 2 = q11EdgeS005G018082E2LogH4 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH4 = N3.frac (543849818280025040593588) (4851969218345282369748731) := by simp only [q11EdgeS005G018082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43667722965107541327738579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42679146174942995593561 : Int) * (1 : Int) * (43667722965107541327738579 : Int) = (42679146174942995593561 : Int) * 3969792996827958302521689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH5) = N3.frac (42679146174942995593561) (43667722965107541327738579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43667722965107541327738579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4851969218345282369748731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43667722965107541327738579 + (42679146174942995593561 : Int) * 9) * (4851969218345282369748731 : Int) = (543849818280025040593588 : Int) * 9 * 43667722965107541327738579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH5)) = N3.frac (543849818280025040593588) (4851969218345282369748731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4851969218345282369748731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4851969218345282369748731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (543849818280025040593588 : Int) * 4851969218345282369748731 = (543849818280025040593588 : Int) * 4851969218345282369748731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH5)) = q11EdgeS005G018082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 4 1 q11EdgeS005G018082E2LogH5 q11EdgeS005G018082E2LogH4 q11EdgeS005G018082E2LogH5_exact hBridge32
theorem q11EdgeS005G018082E2LogH3_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 3 3 = q11EdgeS005G018082E2LogH3 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH3 = N3.frac (19423790745053050476657938095067881139057422534735) (134829193966683474012856085696635724497246254086613) := by simp only [q11EdgeS005G018082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E2LogH4 = N3.frac (543849818280025040593588) (4851969218345282369748731) := by simp only [q11EdgeS005G018082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4851969218345282369748731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19261313423811924858979440813805103499606607726659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42679146174942995593561 : Int) * (543849818280025040593588 : Int) * (19261313423811924858979440813805103499606607726659 : Int) = (23211045891589373954071040180396805635830686868 : Int) * 3969792996827958302521689 * 4851969218345282369748731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH4) = N3.frac (23211045891589373954071040180396805635830686868) (19261313423811924858979440813805103499606607726659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19261313423811924858979440813805103499606607726659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (134829193966683474012856085696635724497246254086613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19261313423811924858979440813805103499606607726659 + (23211045891589373954071040180396805635830686868 : Int) * 7) * (134829193966683474012856085696635724497246254086613 : Int) = (19423790745053050476657938095067881139057422534735 : Int) * 7 * 19261313423811924858979440813805103499606607726659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH4)) = N3.frac (19423790745053050476657938095067881139057422534735) (134829193966683474012856085696635724497246254086613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134829193966683474012856085696635724497246254086613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (134829193966683474012856085696635724497246254086613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19423790745053050476657938095067881139057422534735 : Int) * 134829193966683474012856085696635724497246254086613 = (19423790745053050476657938095067881139057422534735 : Int) * 134829193966683474012856085696635724497246254086613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH4)) = q11EdgeS005G018082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 3 2 q11EdgeS005G018082E2LogH4 q11EdgeS005G018082E2LogH3 q11EdgeS005G018082E2LogH4_exact hBridge32
theorem q11EdgeS005G018082E2LogH2_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 2 4 = q11EdgeS005G018082E2LogH2 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH2 = N3.frac (77055563428470940477287215202069777200011247464907059284384291071663036576) (382317135697784616465862074314936332593285486298960479606574686756655035255) := by simp only [q11EdgeS005G018082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E2LogH3 = N3.frac (19423790745053050476657938095067881139057422534735) (134829193966683474012856085696635724497246254086613) := by simp only [q11EdgeS005G018082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134829193966683474012856085696635724497246254086613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76463427139556923293172414862987266518657097259792095921314937351331007051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42679146174942995593561 : Int) * (19423790745053050476657938095067881139057422534735 : Int) * (76463427139556923293172414862987266518657097259792095921314937351331007051 : Int) = (118427257782803436822960067816502136270830041022992672613870744066405905 : Int) * 3969792996827958302521689 * 134829193966683474012856085696635724497246254086613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH3) = N3.frac (118427257782803436822960067816502136270830041022992672613870744066405905) (76463427139556923293172414862987266518657097259792095921314937351331007051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76463427139556923293172414862987266518657097259792095921314937351331007051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (382317135697784616465862074314936332593285486298960479606574686756655035255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76463427139556923293172414862987266518657097259792095921314937351331007051 + (118427257782803436822960067816502136270830041022992672613870744066405905 : Int) * 5) * (382317135697784616465862074314936332593285486298960479606574686756655035255 : Int) = (77055563428470940477287215202069777200011247464907059284384291071663036576 : Int) * 5 * 76463427139556923293172414862987266518657097259792095921314937351331007051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH3)) = N3.frac (77055563428470940477287215202069777200011247464907059284384291071663036576) (382317135697784616465862074314936332593285486298960479606574686756655035255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382317135697784616465862074314936332593285486298960479606574686756655035255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (382317135697784616465862074314936332593285486298960479606574686756655035255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77055563428470940477287215202069777200011247464907059284384291071663036576 : Int) * 382317135697784616465862074314936332593285486298960479606574686756655035255 = (77055563428470940477287215202069777200011247464907059284384291071663036576 : Int) * 382317135697784616465862074314936332593285486298960479606574686756655035255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH3)) = q11EdgeS005G018082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 2 3 q11EdgeS005G018082E2LogH3 q11EdgeS005G018082E2LogH2 q11EdgeS005G018082E2LogH3_exact hBridge32
theorem q11EdgeS005G018082E2LogH1_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 1 5 = q11EdgeS005G018082E2LogH1 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH1 = N3.frac (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701) (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695) := by simp only [q11EdgeS005G018082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E2LogH2 = N3.frac (77055563428470940477287215202069777200011247464907059284384291071663036576) (382317135697784616465862074314936332593285486298960479606574686756655035255) := by simp only [q11EdgeS005G018082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (382317135697784616465862074314936332593285486298960479606574686756655035255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42679146174942995593561 : Int) * (77055563428470940477287215202069777200011247464907059284384291071663036576 : Int) * (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) = (3288665655156302918713802623272550326605444997105318949441767083124446827757359538187368773087136 : Int) * 3969792996827958302521689 * 382317135697784616465862074314936332593285486298960479606574686756655035255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH2) = N3.frac (3288665655156302918713802623272550326605444997105318949441767083124446827757359538187368773087136) (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 + (3288665655156302918713802623272550326605444997105318949441767083124446827757359538187368773087136 : Int) * 3) * (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) = (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701 : Int) * 3 * 1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH2)) = N3.frac (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701) (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701 : Int) * 1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 = (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701 : Int) * 1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH2)) = q11EdgeS005G018082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 1 4 q11EdgeS005G018082E2LogH2 q11EdgeS005G018082E2LogH1 q11EdgeS005G018082E2LogH2_exact hBridge32
theorem q11EdgeS005G018082E2LogH0_exact : hsum (q11EdgeS005G018082E2LogY ^ 2) 0 6 = q11EdgeS005G018082E2LogH0 := by
  have hBridge1 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge8 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082E2LogH0 = N3.frac (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116) (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855) := by simp only [q11EdgeS005G018082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082E2LogH1 = N3.frac (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701) (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695) := by simp only [q11EdgeS005G018082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42679146174942995593561 : Int) * (509195294941952832872052974667707121696673064662903986374298807802940018385133494847811550672135701 : Int) * (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) = (21732020424420816718551996417989238351528526790199894347806759173984593792192667936071194267813921920330900407868033821261 : Int) * 3969792996827958302521689 * 1517719887860389589860017516133303714110202858997396002274571122159446714672128405928872545697145695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH1) = N3.frac (21732020424420816718551996417989238351528526790199894347806759173984593792192667936071194267813921920330900407868033821261) (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 + (21732020424420816718551996417989238351528526790199894347806759173984593792192667936071194267813921920330900407868033821261 : Int) * 1) * (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) = (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116 : Int) * 1 * 6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH1)) = N3.frac (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116) (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116 : Int) * 6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 = (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116 : Int) * 6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082E2LogY ^ 2) * q11EdgeS005G018082E2LogH1)) = q11EdgeS005G018082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 0 5 q11EdgeS005G018082E2LogH1 q11EdgeS005G018082E2LogH0 q11EdgeS005G018082E2LogH1_exact hBridge32
theorem q11EdgeS005G018082E2LogP0_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082E2LogP0 := by
  have hBridge1 : q11EdgeS005G018082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082E2LogP1_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082E2LogP1 := by
  have hBridge1 : q11EdgeS005G018082E2LogP1 = N3.frac (42679146174942995593561) (3969792996827958302521689) := by simp only [q11EdgeS005G018082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge10 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42679146174942995593561 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1 * 3969792996827958302521689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogP0 * (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42679146174942995593561 : Int) * 3969792996827958302521689 = (42679146174942995593561 : Int) * 3969792996827958302521689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E2LogP0 * (q11EdgeS005G018082E2LogY ^ 2)) = q11EdgeS005G018082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 0 q11EdgeS005G018082E2LogP0 q11EdgeS005G018082E2LogP1 q11EdgeS005G018082E2LogP0_exact hBridge19
theorem q11EdgeS005G018082E2LogP2_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082E2LogP2 := by
  have hBridge1 : q11EdgeS005G018082E2LogP2 = N3.frac (1821509518222151331834944865060703462704660721) (15759256437664302157346815211295084681496315412721) := by simp only [q11EdgeS005G018082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E2LogP1 = N3.frac (42679146174942995593561) (3969792996827958302521689) := by simp only [q11EdgeS005G018082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge10 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge9.trans hBridge8
  have hInt11 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15759256437664302157346815211295084681496315412721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42679146174942995593561 : Int) * (42679146174942995593561 : Int) * (15759256437664302157346815211295084681496315412721 : Int) = (1821509518222151331834944865060703462704660721 : Int) * 3969792996827958302521689 * 3969792996827958302521689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogP1 * (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (1821509518222151331834944865060703462704660721) (15759256437664302157346815211295084681496315412721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15759256437664302157346815211295084681496315412721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15759256437664302157346815211295084681496315412721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1821509518222151331834944865060703462704660721 : Int) * 15759256437664302157346815211295084681496315412721 = (1821509518222151331834944865060703462704660721 : Int) * 15759256437664302157346815211295084681496315412721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E2LogP1 * (q11EdgeS005G018082E2LogY ^ 2)) = q11EdgeS005G018082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 1 q11EdgeS005G018082E2LogP1 q11EdgeS005G018082E2LogP2 q11EdgeS005G018082E2LogP1_exact hBridge19
theorem q11EdgeS005G018082E2LogP3_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082E2LogP3 := by
  have hBridge1 : q11EdgeS005G018082E2LogP3 = N3.frac (77740470987253188745445300277778528976349799414744621017040517217481) (62560985841455664512595612160625945333446715939829896662894039651089005769) := by simp only [q11EdgeS005G018082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E2LogP2 = N3.frac (1821509518222151331834944865060703462704660721) (15759256437664302157346815211295084681496315412721) := by simp only [q11EdgeS005G018082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge10 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge9.trans hBridge8
  have hInt11 : (15759256437664302157346815211295084681496315412721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62560985841455664512595612160625945333446715939829896662894039651089005769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1821509518222151331834944865060703462704660721 : Int) * (42679146174942995593561 : Int) * (62560985841455664512595612160625945333446715939829896662894039651089005769 : Int) = (77740470987253188745445300277778528976349799414744621017040517217481 : Int) * 15759256437664302157346815211295084681496315412721 * 3969792996827958302521689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogP2 * (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (77740470987253188745445300277778528976349799414744621017040517217481) (62560985841455664512595612160625945333446715939829896662894039651089005769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62560985841455664512595612160625945333446715939829896662894039651089005769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62560985841455664512595612160625945333446715939829896662894039651089005769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77740470987253188745445300277778528976349799414744621017040517217481 : Int) * 62560985841455664512595612160625945333446715939829896662894039651089005769 = (77740470987253188745445300277778528976349799414744621017040517217481 : Int) * 62560985841455664512595612160625945333446715939829896662894039651089005769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E2LogP2 * (q11EdgeS005G018082E2LogY ^ 2)) = q11EdgeS005G018082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 2 q11EdgeS005G018082E2LogP2 q11EdgeS005G018082E2LogP3 q11EdgeS005G018082E2LogP2_exact hBridge19
theorem q11EdgeS005G018082E2LogP4_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082E2LogP4 := by
  have hBridge1 : q11EdgeS005G018082E2LogP4 = N3.frac (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841) (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841) := by simp only [q11EdgeS005G018082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E2LogP3 = N3.frac (77740470987253188745445300277778528976349799414744621017040517217481) (62560985841455664512595612160625945333446715939829896662894039651089005769) := by simp only [q11EdgeS005G018082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge10 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge9.trans hBridge8
  have hInt11 : (62560985841455664512595612160625945333446715939829896662894039651089005769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77740470987253188745445300277778528976349799414744621017040517217481 : Int) * (42679146174942995593561 : Int) * (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 : Int) = (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841 : Int) * 62560985841455664512595612160625945333446715939829896662894039651089005769 * 3969792996827958302521689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogP3 * (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841) (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841 : Int) * 248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 = (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841 : Int) * 248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E2LogP3 * (q11EdgeS005G018082E2LogY ^ 2)) = q11EdgeS005G018082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 3 q11EdgeS005G018082E2LogP3 q11EdgeS005G018082E2LogP4 q11EdgeS005G018082E2LogP3_exact hBridge19
theorem q11EdgeS005G018082E2LogP5_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082E2LogP5 := by
  have hBridge1 : q11EdgeS005G018082E2LogP5 = N3.frac (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801) (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449) := by simp only [q11EdgeS005G018082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E2LogP4 = N3.frac (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841) (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841) := by simp only [q11EdgeS005G018082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge10 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge9.trans hBridge8
  have hInt11 : (248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3317896924973893854796808167662633798051029320288019748096775173516631465096778935720239841 : Int) * (42679146174942995593561 : Int) * (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 : Int) = (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801 : Int) * 248354163468063751068002866276358789581669558745028436735838910898818553309984648242906416568623841 * 3969792996827958302521689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogP4 * (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801) (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801 : Int) * 985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 = (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801 : Int) * 985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E2LogP4 * (q11EdgeS005G018082E2LogY ^ 2)) = q11EdgeS005G018082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 4 q11EdgeS005G018082E2LogP4 q11EdgeS005G018082E2LogP5 q11EdgeS005G018082E2LogP4_exact hBridge19
theorem q11EdgeS005G018082E2LogP6_exact : (q11EdgeS005G018082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082E2LogP6 := by
  have hBridge1 : q11EdgeS005G018082E2LogP6 = N3.frac (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361) (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361) := by simp only [q11EdgeS005G018082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082E2LogP5 = N3.frac (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801) (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449) := by simp only [q11EdgeS005G018082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge10 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge9.trans hBridge8
  have hInt11 : (985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (141605007854354689142973280576344174249965954836125968808872941490364336123773491910302492251176227767905075263801 : Int) * (42679146174942995593561 : Int) * (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 : Int) = (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361 : Int) * 985914618868585440280457427999318773188572017762086196736457016524052704950427842254738720440577938724673703424346784987449 * 3969792996827958302521689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082E2LogP5 * (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361) (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361 : Int) * 3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 = (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361 : Int) * 3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082E2LogP5 * (q11EdgeS005G018082E2LogY ^ 2)) = q11EdgeS005G018082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2LogY ^ 2) 5 q11EdgeS005G018082E2LogP5 q11EdgeS005G018082E2LogP6 q11EdgeS005G018082E2LogP5_exact hBridge19
def q11EdgeS005G018082E2LogPositive : QI := ⟨((1295414422649 : Rat) / 1099511627776), ((323853605663 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082E2LogPositive_exact : logPos q11EdgeS005G018082E2LogArgument q11EdgeS005G018082E2LogK = q11EdgeS005G018082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082E2LogArgument q11EdgeS005G018082E2LogK q11EdgeS005G018082E2LogDown q11EdgeS005G018082E2LogUp q11EdgeS005G018082E2LogY q11EdgeS005G018082E2LogH0 q11EdgeS005G018082E2LogP6 q11EdgeS005G018082E2LogPositive
    q11EdgeS005G018082E2LogDown_exact q11EdgeS005G018082E2LogUp_exact q11EdgeS005G018082E2LogY_exact q11EdgeS005G018082E2LogH0_exact q11EdgeS005G018082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E2LogDown = N3.frac (892922310107) (1099511627776) := by simp only [q11EdgeS005G018082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082E2LogUp = N3.frac (223230577527) (274877906944) := by simp only [q11EdgeS005G018082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082E2LogY = N3.frac (-206589317669) (1992433937883) := by simp only [q11EdgeS005G018082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082E2LogH0 = N3.frac (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116) (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855) := by simp only [q11EdgeS005G018082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082E2LogP6 = N3.frac (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361) (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361) := by simp only [q11EdgeS005G018082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (892922310107 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1992433937883 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-206589317669 : Int) * 1 < (0 : Int) * 1992433937883 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G018082E2LogY) = N3.frac (206589317669) (1992433937883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-206589317669) (1992433937883))
  have hInt18 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-206589317669 : Int) * (6046765802399109618432458500858270630059468635336282207737266304598751124044807259492807819182456880793336865778876164300116 : Int) * (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) = (-1249197221221875339285096547054468780339328346266829123655666758290401111545963511121236990377851696418109534502921063016408901377549604 : Int) * 1992433937883 * 6025033781974688801713906504440281391707940108546082313389459545424766530252614591556736624914642958873005965371008130478855 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0) = N3.frac (-1249197221221875339285096547054468780339328346266829123655666758290401111545963511121236990377851696418109534502921063016408901377549604) (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1249197221221875339285096547054468780339328346266829123655666758290401111545963511121236990377851696418109534502921063016408901377549604 : Int) * (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) = (-2498394442443750678570193094108937560678656692533658247311333516580802223091927022242473980755703392836219069005842126032817802755099208 : Int) * 1 * 12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) = N3.frac (-2498394442443750678570193094108937560678656692533658247311333516580802223091927022242473980755703392836219069005842126032817802755099208) (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7798141262791762631000254739541925082844962036886259725837850646652728857071143088763985582982643116802208561811696045847086922850567694250733563692480141698763 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (206589317669 : Int) * (6043580829319954778808114693821109710457076867746773496235987664503298225567135558811390061311525878791793982944643066441266402651985361 : Int) * (7798141262791762631000254739541925082844962036886259725837850646652728857071143088763985582982643116802208561811696045847086922850567694250733563692480141698763 : Int) = (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * 1992433937883 * 3913876949454816119522688147227333364199380567114987203249648796854080572433549119628934382254649408368992830612418632184903037330315415264915281361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) = N3.frac (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509) (7798141262791762631000254739541925082844962036886259725837850646652728857071143088763985582982643116802208561811696045847086922850567694250733563692480141698763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1992433937883 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-206589317669 : Int) * (-206589317669 : Int) * (3969792996827958302521689 : Int) = (42679146174942995593561 : Int) * 1992433937883 * 1992433937883 := by decide +kernel
  have hBridge37 : (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) = N3.frac (42679146174942995593561) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G018082E2LogY ^ 2) = (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogY) := pow_two q11EdgeS005G018082E2LogY
  have hBridge39 : (q11EdgeS005G018082E2LogY ^ 2) = N3.frac (42679146174942995593561) (3969792996827958302521689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3969792996827958302521689 - (42679146174942995593561 : Int) * 1) * (3969792996827958302521689 : Int) = (3927113850653015306928128 : Int) * 1 * 3969792996827958302521689 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2)) = N3.frac (3927113850653015306928128) (3969792996827958302521689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7798141262791762631000254739541925082844962036886259725837850646652728857071143088763985582982643116802208561811696045847086922850567694250733563692480141698763 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3969792996827958302521689 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7714303639239733435718567292841311096037703930071788686308529275198004891977389528683275713556679762986055727173696522737900818849759963141055051835791456075776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3927113850653015306928128 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * 3969792996827958302521689 * (7714303639239733435718567292841311096037703930071788686308529275198004891977389528683275713556679762986055727173696522737900818849759963141055051835791456075776 : Int) = (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * 7798141262791762631000254739541925082844962036886259725837850646652728857071143088763985582982643116802208561811696045847086922850567694250733563692480141698763 * (3927113850653015306928128 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))) = N3.frac (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509) (7714303639239733435718567292841311096037703930071788686308529275198004891977389528683275713556679762986055727173696522737900818849759963141055051835791456075776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7714303639239733435718567292841311096037703930071788686308529275198004891977389528683275713556679762986055727173696522737900818849759963141055051835791456075776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * (3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 : Int) = (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * 1 * 7714303639239733435718567292841311096037703930071788686308529275198004891977389528683275713556679762986055727173696522737900818849759963141055051835791456075776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2)))) = N3.frac (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509) (3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G018082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G018082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G018082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((223230577527 : Int) * 1099511627776 - (892922310107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G018082E2LogUp - q11EdgeS005G018082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (892922310107 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (892922310107 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (892922310107 : Int) = (1 : Int) * 1099511627776 * (892922310107 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082E2LogUp - q11EdgeS005G018082E2LogDown) / q11EdgeS005G018082E2LogDown) = N3.frac (1) (892922310107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2498394442443750678570193094108937560678656692533658247311333516580802223091927022242473980755703392836219069005842126032817802755099208 : Int) * 3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 - (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * 12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965) * (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) = (-44151657386987838930578639794148174918259718965265018051632076604933941316709484956858973723846524119565116624311784093866879511752443037739387065764674811144803 : Int) * 12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 * 3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) = N3.frac (-44151657386987838930578639794148174918259718965265018051632076604933941316709484956858973723846524119565116624311784093866879511752443037739387065764674811144803) (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G018082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-44151657386987838930578639794148174918259718965265018051632076604933941316709484956858973723846524119565116624311784093866879511752443037739387065764674811144803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840) * (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 : Int) = (23836276300119517354165682151279360673438711302781873701999661561645472639063931686808067853955944909553117882662016212153200637826143420173770402368682320339437883401045287181 : Int) * 212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogK : Rat) * L2.lo)) = N3.frac (23836276300119517354165682151279360673438711302781873701999661561645472639063931686808067853955944909553117882662016212153200637826143420173770402368682320339437883401045287181) (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2498394442443750678570193094108937560678656692533658247311333516580802223091927022242473980755703392836219069005842126032817802755099208 : Int) * 3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 + (1248539239806658607039904235676795905431717664220089690063686231412037272219932985645672093431756206544832317052953634494853058188127867797166643509 : Int) * 12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965) * (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) = (-44151657386850499614199907347373785452335271415667529108567866739026935831254160856914781095425500189287623441591852538991054611958009201338693000306986480358813 : Int) * 12004481784097933673032301296205237278089258733508789245438819379115790693787115341412094396795372799296302091293507662491594942114963965 * 3857151819619866717859283646420655548018851965035894343154264637599002445988694764341637856778339881493027863586848261368950409424879981570527525917895728037888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) = N3.frac (-44151657386850499614199907347373785452335271415667529108567866739026935831254160856914781095425500189287623441591852538991054611958009201338693000306986480358813) (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (892922310107 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-44151657386850499614199907347373785452335271415667529108567866739026935831254160856914781095425500189287623441591852538991054611958009201338693000306986480358813 : Int) * 892922310107 + (1 : Int) * 212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840) * (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) = (-44151657386612916402673171873770376545598949302582180852484040223960339367833038236579179791362573659220214156270149983515814575745405678593674094851861284705693 : Int) * 212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 * 892922310107 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogUp - q11EdgeS005G018082E2LogDown) / q11EdgeS005G018082E2LogDown)) = N3.frac (-44151657386612916402673171873770376545598949302582180852484040223960339367833038236579179791362573659220214156270149983515814575745405678593674094851861284705693) (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G018082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-44151657386612916402673171873770376545598949302582180852484040223960339367833038236579179791362573659220214156270149983515814575745405678593674094851861284705693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840) * (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 : Int) = (23836276300155272752756700315011506336855124692349163942233093387009351874009554686992669084724406793519800567778521977812084495648713330976258492497538056538994999704581562099 : Int) * 212143350079092669482260600553136055141036858076974188873484555067945134529378212038790082122808693482116532497276654375292272518368398986379013925484265042083840 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogUp - q11EdgeS005G018082E2LogDown) / q11EdgeS005G018082E2LogDown)) + ((q11EdgeS005G018082E2LogK : Rat) * L2.hi)) = N3.frac (23836276300155272752756700315011506336855124692349163942233093387009351874009554686992669084724406793519800567778521977812084495648713330976258492497538056538994999704581562099) (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1295414422649 : Int) * 20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 ≤ (23836276300119517354165682151279360673438711302781873701999661561645472639063931686808067853955944909553117882662016212153200637826143420173770402368682320339437883401045287181 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (23836276300119517354165682151279360673438711302781873701999661561645472639063931686808067853955944909553117882662016212153200637826143420173770402368682320339437883401045287181 : Int) * 1099511627776 < ((1295414422649 : Int)+1) * 20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogK : Rat) * L2.lo))) = N3.frac (1295414422649) 1099511627776 := root129_rdn_cert (1295414422649 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1295414422652 : Int)-1) * 20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 < (23836276300155272752756700315011506336855124692349163942233093387009351874009554686992669084724406793519800567778521977812084495648713330976258492497538056538994999704581562099 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (23836276300155272752756700315011506336855124692349163942233093387009351874009554686992669084724406793519800567778521977812084495648713330976258492497538056538994999704581562099 : Int) * 1099511627776 ≤ (1295414422652 : Int) * 20231566436681048343874034934342961801627813155839365851734595782084001019418545917395599567681187961780217408874192655114390613400306604993726151035715584000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogUp - q11EdgeS005G018082E2LogDown) / q11EdgeS005G018082E2LogDown)) + ((q11EdgeS005G018082E2LogK : Rat) * L2.hi))) = N3.frac (1295414422652) 1099511627776 := root129_rup_cert (1295414422652 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G018082E2LogPositive.lo = N3.frac (1295414422649) (1099511627776) := by simp only [q11EdgeS005G018082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G018082E2LogPositive.hi = N3.frac (323853605663) (274877906944) := by simp only [q11EdgeS005G018082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1295414422649 : Int) * 1099511627776 = (1295414422649 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogK : Rat) * L2.lo))) = q11EdgeS005G018082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1295414422652 : Int) * 274877906944 = (323853605663 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G018082E2LogY * q11EdgeS005G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082E2LogY) * q11EdgeS005G018082E2LogP6) / ((1 : Rat) - (q11EdgeS005G018082E2LogY ^ 2))))) + ((q11EdgeS005G018082E2LogUp - q11EdgeS005G018082E2LogDown) / q11EdgeS005G018082E2LogDown)) + ((q11EdgeS005G018082E2LogK : Rat) * L2.hi))) = q11EdgeS005G018082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G018082E2LogValue : QI := ⟨((1295414422649 : Rat) / 1099511627776), ((323853605663 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082E2LogValue_exact : logI q11EdgeS005G018082E2LogArgument = q11EdgeS005G018082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082E2LogArgument q11EdgeS005G018082E2LogK q11EdgeS005G018082E2LogPositive q11EdgeS005G018082E2LogValue q11EdgeS005G018082E2LogK_exact q11EdgeS005G018082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E2LogArgument = N3.frac (1263233171991922798484019564586075039805480881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (1263233171991922798484019564586075039805480881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082E2LogPositive.lo = N3.frac (1295414422649) (1099511627776) := by simp only [q11EdgeS005G018082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082E2LogPositive.hi = N3.frac (323853605663) (274877906944) := by simp only [q11EdgeS005G018082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082E2LogValue.lo = N3.frac (1295414422649) (1099511627776) := by simp only [q11EdgeS005G018082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082E2LogValue.hi = N3.frac (323853605663) (274877906944) := by simp only [q11EdgeS005G018082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1295414422649 : Int) * 1099511627776 = (1295414422649 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082E2LogPositive.lo = q11EdgeS005G018082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (323853605663 : Int) * 274877906944 = (323853605663 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082E2LogPositive.hi = q11EdgeS005G018082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082E2AtanMagnitude : Rat := ((29618741966508794104391 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082E2AtanReduced : Rat := ((19645948597950000000000 : Rat) / 29618741966508794104391)
def q11EdgeS005G018082E2AtanRatio : Rat := ((-10272431507726382313173 : Rat) / 177412813659885176417564)
def q11EdgeS005G018082E2AtanDown : Rat := ((-63663146169 : Rat) / 1099511627776)
def q11EdgeS005G018082E2AtanUp : Rat := ((-7957893271 : Rat) / 137438953472)
def q11EdgeS005G018082E2AtanIndex : Nat := 3
theorem q11EdgeS005G018082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082E2AtanArgument = q11EdgeS005G018082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082E2AtanArgument = N3.frac (-29618741966508794104391) (19645948597950000000000) := by simp only [q11EdgeS005G018082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-29618741966508794104391 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082E2AtanArgument) = N3.frac (29618741966508794104391) (19645948597950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-29618741966508794104391) (19645948597950000000000))
  have hBridge8 : q11EdgeS005G018082E2AtanMagnitude = N3.frac (29618741966508794104391) (19645948597950000000000) := by simp only [q11EdgeS005G018082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (29618741966508794104391 : Int) * 19645948597950000000000 = (29618741966508794104391 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082E2AtanArgument) = q11EdgeS005G018082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082E2AtanMagnitude = q11EdgeS005G018082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G018082E2AtanMagnitude = N3.frac (29618741966508794104391) (19645948597950000000000) := by simp only [q11EdgeS005G018082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 19645948597950000000000 < (29618741966508794104391 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 19645948597950000000000 * (29618741966508794104391 : Int) = (19645948597950000000000 : Int) * 1 * (29618741966508794104391 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G018082E2AtanMagnitude) = N3.frac (19645948597950000000000) (29618741966508794104391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G018082E2AtanReduced = N3.frac (19645948597950000000000) (29618741966508794104391) := by simp only [q11EdgeS005G018082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (19645948597950000000000 : Int) * 29618741966508794104391 = (19645948597950000000000 : Int) * 29618741966508794104391 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G018082E2AtanMagnitude) = q11EdgeS005G018082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G018082E2AtanIndex_exact : atIdx q11EdgeS005G018082E2AtanReduced = q11EdgeS005G018082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G018082E2AtanReduced = N3.frac (19645948597950000000000) (29618741966508794104391) := by simp only [q11EdgeS005G018082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (29618741966508794104391 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 29618741966508794104391 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (29618741966508794104391 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 29618741966508794104391 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (29618741966508794104391 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 29618741966508794104391 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G018082E2AtanIndex]
theorem q11EdgeS005G018082E2AtanRatio_exact : (q11EdgeS005G018082E2AtanReduced - (q11EdgeS005G018082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082E2AtanReduced * ((q11EdgeS005G018082E2AtanIndex : Rat) / 4)) = q11EdgeS005G018082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G018082E2AtanReduced = N3.frac (19645948597950000000000) (29618741966508794104391) := by simp only [q11EdgeS005G018082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G018082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G018082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (118474967866035176417564 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19645948597950000000000 : Int) * 4 - (3 : Int) * 29618741966508794104391) * (118474967866035176417564 : Int) = (-10272431507726382313173 : Int) * 29618741966508794104391 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082E2AtanReduced - ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10272431507726382313173) (118474967866035176417564) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19645948597950000000000 : Int) * (3 : Int) * (29618741966508794104391 : Int) = (14734461448462500000000 : Int) * 29618741966508794104391 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082E2AtanReduced * ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (14734461448462500000000) (29618741966508794104391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 29618741966508794104391 + (14734461448462500000000 : Int) * 1) * (29618741966508794104391 : Int) = (44353203414971294104391 : Int) * 1 * 29618741966508794104391 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082E2AtanReduced * ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (44353203414971294104391) (29618741966508794104391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118474967866035176417564 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29618741966508794104391 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (177412813659885176417564 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44353203414971294104391 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10272431507726382313173 : Int) * 29618741966508794104391 * (177412813659885176417564 : Int) = (-10272431507726382313173 : Int) * 118474967866035176417564 * (44353203414971294104391 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082E2AtanReduced - ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082E2AtanReduced * ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10272431507726382313173) (177412813659885176417564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082E2AtanRatio = N3.frac (-10272431507726382313173) (177412813659885176417564) := by simp only [q11EdgeS005G018082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (177412813659885176417564 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (177412813659885176417564 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-10272431507726382313173 : Int) * 177412813659885176417564 = (-10272431507726382313173 : Int) * 177412813659885176417564 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082E2AtanReduced - ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082E2AtanReduced * ((q11EdgeS005G018082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082E2AtanDown_exact : rdn q11EdgeS005G018082E2AtanRatio = q11EdgeS005G018082E2AtanDown := by
  have hBridge1 : q11EdgeS005G018082E2AtanRatio = N3.frac (-10272431507726382313173) (177412813659885176417564) := by simp only [q11EdgeS005G018082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (177412813659885176417564 : Nat) := by decide +kernel
  have hInt3 : (-63663146169 : Int) * 177412813659885176417564 ≤ (-10272431507726382313173 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10272431507726382313173 : Int) * 1099511627776 < ((-63663146169 : Int)+1) * 177412813659885176417564 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082E2AtanRatio) = N3.frac (-63663146169) 1099511627776 := root129_rdn_cert (-63663146169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63663146169 : Int) * 1099511627776 = (-63663146169 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082E2AtanRatio) = q11EdgeS005G018082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082E2AtanUp_exact : rup q11EdgeS005G018082E2AtanRatio = q11EdgeS005G018082E2AtanUp := by
  have hBridge1 : q11EdgeS005G018082E2AtanRatio = N3.frac (-10272431507726382313173) (177412813659885176417564) := by simp only [q11EdgeS005G018082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (177412813659885176417564 : Nat) := by decide +kernel
  have hInt3 : ((-63663146168 : Int)-1) * 177412813659885176417564 < (-10272431507726382313173 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10272431507726382313173 : Int) * 1099511627776 ≤ (-63663146168 : Int) * 177412813659885176417564 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082E2AtanRatio) = N3.frac (-63663146168) 1099511627776 := root129_rup_cert (-63663146168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082E2AtanUp = N3.frac (-7957893271) (137438953472) := by simp only [q11EdgeS005G018082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-63663146168 : Int) * 137438953472 = (-7957893271 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082E2AtanRatio) = q11EdgeS005G018082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082E2AtanH0 : Rat := ((141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G018082E2AtanH1 : Rat := ((117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G018082E2AtanH2 : Rat := ((19388897262962515923575534794269786991586819700829351949545951171593194411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G018082E2AtanH3 : Rat := ((16034712728849482998389630225971327524006458142375 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G018082E2AtanH4 : Rat := ((13261707050139701787378887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082E2AtanP1 : Rat := ((4052996180135459376561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082E2AtanP2 : Rat := ((16426778036192625071512178316658294796186721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082E2AtanP3 : Rat := ((66577668632621772270699666427187956890552253833686583786806846481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082E2AtanP4 : Rat := ((269839036650340435883835464575370931560910505819083631820482690005370188541242696731841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082E2AtanP5 : Rat := ((1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082E2AtanP6 : Rat := ((4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082E2AtanH6_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 6 0 = q11EdgeS005G018082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082E2AtanH5_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 5 1 = q11EdgeS005G018082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4052996180135459376561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH6)) = q11EdgeS005G018082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E2AtanDown ^ 2) 5 0 q11EdgeS005G018082E2AtanH6 q11EdgeS005G018082E2AtanH5 q11EdgeS005G018082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_76fc7956576783dc : q11EdgeS005G018082E2AtanH4 = N3.frac (13261707050139701787378887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanH4_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 4 2 = q11EdgeS005G018082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH4 = N3.frac (13261707050139701787378887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76fc7956576783dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4052996180135459376561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4052996180135459376561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH5) = N3.frac (-4052996180135459376561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4052996180135459376561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261707050139701787378887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH5)) = N3.frac (13261707050139701787378887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261707050139701787378887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261707050139701787378887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH5)) = q11EdgeS005G018082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E2AtanDown ^ 2) 4 1 q11EdgeS005G018082E2AtanH5 q11EdgeS005G018082E2AtanH4 q11EdgeS005G018082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_483d7cbe842d0651 : q11EdgeS005G018082E2AtanH3 = N3.frac (16034712728849482998389630225971327524006458142375) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanH3_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 3 3 = q11EdgeS005G018082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH3 = N3.frac (16034712728849482998389630225971327524006458142375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_483d7cbe842d0651
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E2AtanH4 = N3.frac (13261707050139701787378887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76fc7956576783dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4052996180135459376561 : Int) * (13261707050139701787378887 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5972183112921300264414704843969384601257118623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH4) = N3.frac (-5972183112921300264414704843969384601257118623) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5972183112921300264414704843969384601257118623 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16034712728849482998389630225971327524006458142375 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH4)) = N3.frac (16034712728849482998389630225971327524006458142375) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16034712728849482998389630225971327524006458142375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16034712728849482998389630225971327524006458142375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH4)) = q11EdgeS005G018082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E2AtanDown ^ 2) 3 2 q11EdgeS005G018082E2AtanH4 q11EdgeS005G018082E2AtanH3 q11EdgeS005G018082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2d3f9604082640e : q11EdgeS005G018082E2AtanH2 = N3.frac (19388897262962515923575534794269786991586819700829351949545951171593194411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanH2_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 2 4 = q11EdgeS005G018082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH2 = N3.frac (19388897262962515923575534794269786991586819700829351949545951171593194411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2d3f9604082640e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E2AtanH3 = N3.frac (16034712728849482998389630225971327524006458142375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_483d7cbe842d0651
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4052996180135459376561 : Int) * (16034712728849482998389630225971327524006458142375 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-9284089919942340368147542780463336503100632960491317958343408525124625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH3) = N3.frac (-9284089919942340368147542780463336503100632960491317958343408525124625) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-9284089919942340368147542780463336503100632960491317958343408525124625 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19388897262962515923575534794269786991586819700829351949545951171593194411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH3)) = N3.frac (19388897262962515923575534794269786991586819700829351949545951171593194411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19388897262962515923575534794269786991586819700829351949545951171593194411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19388897262962515923575534794269786991586819700829351949545951171593194411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH3)) = q11EdgeS005G018082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E2AtanDown ^ 2) 2 3 q11EdgeS005G018082E2AtanH3 q11EdgeS005G018082E2AtanH2 q11EdgeS005G018082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24b3caeb502a1e6e : q11EdgeS005G018082E2AtanH1 = N3.frac (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanH1_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 1 5 = q11EdgeS005G018082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH1 = N3.frac (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24b3caeb502a1e6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E2AtanH2 = N3.frac (19388897262962515923575534794269786991586819700829351949545951171593194411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2d3f9604082640e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-4052996180135459376561 : Int) * (19388897262962515923575534794269786991586819700829351949545951171593194411 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-78583126543825940456886996145552109631539021126928724632164349382668885934506111628024529600571 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH2) = N3.frac (-78583126543825940456886996145552109631539021126928724632164349382668885934506111628024529600571) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-78583126543825940456886996145552109631539021126928724632164349382668885934506111628024529600571 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH2)) = N3.frac (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH2)) = q11EdgeS005G018082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E2AtanDown ^ 2) 1 4 q11EdgeS005G018082E2AtanH2 q11EdgeS005G018082E2AtanH1 q11EdgeS005G018082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_deef67f77b9cc8d8 : q11EdgeS005G018082E2AtanH0 = N3.frac (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanH0_exact : hsum (-q11EdgeS005G018082E2AtanDown ^ 2) 0 6 = q11EdgeS005G018082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge8 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (-4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082E2AtanH0 = N3.frac (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_deef67f77b9cc8d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082E2AtanH1 = N3.frac (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24b3caeb502a1e6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-4052996180135459376561 : Int) * (117243537596018576710355532850888709974254131666235116173190795382074078260131711916378841192709967 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-158395870007410470374890260721158588627806077873457989289428376355191237636631449043393362688272824163860725929303627829 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH1) = N3.frac (-158395870007410470374890260721158588627806077873457989289428376355191237636631449043393362688272824163860725929303627829) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-158395870007410470374890260721158588627806077873457989289428376355191237636631449043393362688272824163860725929303627829 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH1)) = N3.frac (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082E2AtanDown ^ 2)) * q11EdgeS005G018082E2AtanH1)) = q11EdgeS005G018082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082E2AtanDown ^ 2) 0 5 q11EdgeS005G018082E2AtanH1 q11EdgeS005G018082E2AtanH0 q11EdgeS005G018082E2AtanH1_exact hBridge33
theorem q11EdgeS005G018082E2AtanP0_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b9a4518dc9a1f2e : q11EdgeS005G018082E2AtanP1 = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanP1_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP1 = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b9a4518dc9a1f2e
  have hBridge2 : q11EdgeS005G018082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge10 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4052996180135459376561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E2AtanP0 * (q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4052996180135459376561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4052996180135459376561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E2AtanP0 * (q11EdgeS005G018082E2AtanDown ^ 2)) = q11EdgeS005G018082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2AtanDown ^ 2) 0 q11EdgeS005G018082E2AtanP0 q11EdgeS005G018082E2AtanP1 q11EdgeS005G018082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6bddc401cbfcc857 : q11EdgeS005G018082E2AtanP2 = N3.frac (16426778036192625071512178316658294796186721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanP2_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP2 = N3.frac (16426778036192625071512178316658294796186721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bddc401cbfcc857
  have hBridge2 : q11EdgeS005G018082E2AtanP1 = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b9a4518dc9a1f2e
  have hBridge3 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge10 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4052996180135459376561 : Int) * (4052996180135459376561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16426778036192625071512178316658294796186721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E2AtanP1 * (q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (16426778036192625071512178316658294796186721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16426778036192625071512178316658294796186721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16426778036192625071512178316658294796186721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E2AtanP1 * (q11EdgeS005G018082E2AtanDown ^ 2)) = q11EdgeS005G018082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2AtanDown ^ 2) 1 q11EdgeS005G018082E2AtanP1 q11EdgeS005G018082E2AtanP2 q11EdgeS005G018082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce675377eeb9612a : q11EdgeS005G018082E2AtanP3 = N3.frac (66577668632621772270699666427187956890552253833686583786806846481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanP3_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP3 = N3.frac (66577668632621772270699666427187956890552253833686583786806846481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce675377eeb9612a
  have hBridge2 : q11EdgeS005G018082E2AtanP2 = N3.frac (16426778036192625071512178316658294796186721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bddc401cbfcc857
  have hBridge3 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge10 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16426778036192625071512178316658294796186721 : Int) * (4052996180135459376561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (66577668632621772270699666427187956890552253833686583786806846481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E2AtanP2 * (q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (66577668632621772270699666427187956890552253833686583786806846481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66577668632621772270699666427187956890552253833686583786806846481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (66577668632621772270699666427187956890552253833686583786806846481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E2AtanP2 * (q11EdgeS005G018082E2AtanDown ^ 2)) = q11EdgeS005G018082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2AtanDown ^ 2) 2 q11EdgeS005G018082E2AtanP2 q11EdgeS005G018082E2AtanP3 q11EdgeS005G018082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_627b1913e64f925a : q11EdgeS005G018082E2AtanP4 = N3.frac (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanP4_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP4 = N3.frac (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_627b1913e64f925a
  have hBridge2 : q11EdgeS005G018082E2AtanP3 = N3.frac (66577668632621772270699666427187956890552253833686583786806846481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce675377eeb9612a
  have hBridge3 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge10 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66577668632621772270699666427187956890552253833686583786806846481 : Int) * (4052996180135459376561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E2AtanP3 * (q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E2AtanP3 * (q11EdgeS005G018082E2AtanDown ^ 2)) = q11EdgeS005G018082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2AtanDown ^ 2) 3 q11EdgeS005G018082E2AtanP3 q11EdgeS005G018082E2AtanP4 q11EdgeS005G018082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_065789d553f76d38 : q11EdgeS005G018082E2AtanP5 = N3.frac (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanP5_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP5 = N3.frac (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_065789d553f76d38
  have hBridge2 : q11EdgeS005G018082E2AtanP4 = N3.frac (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_627b1913e64f925a
  have hBridge3 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge10 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269839036650340435883835464575370931560910505819083631820482690005370188541242696731841 : Int) * (4052996180135459376561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E2AtanP4 * (q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E2AtanP4 * (q11EdgeS005G018082E2AtanDown ^ 2)) = q11EdgeS005G018082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2AtanDown ^ 2) 4 q11EdgeS005G018082E2AtanP4 q11EdgeS005G018082E2AtanP5 q11EdgeS005G018082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac666899d01898db : q11EdgeS005G018082E2AtanP6 = N3.frac (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanP6_exact : (q11EdgeS005G018082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G018082E2AtanP6 = N3.frac (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac666899d01898db
  have hBridge2 : q11EdgeS005G018082E2AtanP5 = N3.frac (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_065789d553f76d38
  have hBridge3 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63663146169 : Int) * (-63663146169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4052996180135459376561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082E2AtanDown ^ 2) = (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanDown) := pow_two q11EdgeS005G018082E2AtanDown
  have hBridge10 : (q11EdgeS005G018082E2AtanDown ^ 2) = N3.frac (4052996180135459376561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1093656584795262010013196006865737052748293264391176466584711019770611800301756093788861819102869574057778801 : Int) * (4052996180135459376561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082E2AtanP5 * (q11EdgeS005G018082E2AtanDown ^ 2)) = N3.frac (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082E2AtanP5 * (q11EdgeS005G018082E2AtanDown ^ 2)) = q11EdgeS005G018082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082E2AtanDown ^ 2) 5 q11EdgeS005G018082E2AtanP5 q11EdgeS005G018082E2AtanP6 q11EdgeS005G018082E2AtanP5_exact hBridge19
def q11EdgeS005G018082E2AtanSeries : QI := ⟨((-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367 : Rat) / (715 * 2 ^ 520)), ((-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G018082E2AtanShifted : QI := ⟨((137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593 : Rat) / (68187713623046875 * 2 ^ 520)), ((137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G018082E2AtanPositive : QI := ⟨((230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593 : Rat) / (68187713623046875 * 2 ^ 520)), ((230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G018082E2AtanValue : QI := ⟨((-270791004669 : Rat) / 274877906944), ((-541582009337 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_38d51b569b9db53a : q11EdgeS005G018082E2AtanSeries.lo = N3.frac (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20431a83cee294f0 : q11EdgeS005G018082E2AtanSeries.hi = N3.frac (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanSeries_exact : atser q11EdgeS005G018082E2AtanRatio = q11EdgeS005G018082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082E2AtanRatio q11EdgeS005G018082E2AtanDown q11EdgeS005G018082E2AtanUp q11EdgeS005G018082E2AtanH0 q11EdgeS005G018082E2AtanP6 q11EdgeS005G018082E2AtanSeries
    q11EdgeS005G018082E2AtanDown_exact q11EdgeS005G018082E2AtanUp_exact q11EdgeS005G018082E2AtanH0_exact q11EdgeS005G018082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E2AtanDown = N3.frac (-63663146169) (1099511627776) := by simp only [q11EdgeS005G018082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082E2AtanUp = N3.frac (-7957893271) (137438953472) := by simp only [q11EdgeS005G018082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082E2AtanH0 = N3.frac (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_deef67f77b9cc8d8
  have hBridge7 : q11EdgeS005G018082E2AtanP6 = N3.frac (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac666899d01898db
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-63663146169 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-63663146169 : Int) * (141865347424772561960700664199444494499506012527733835216396836233380427973289634255587101067719307904810813732571808507851 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-9031594349419263343684695618584620221924367773847464317708431530634853583047314413385991120185190266607487972948551521323995997072819 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanH0) = N3.frac (-9031594349419263343684695618584620221924367773847464317708431530634853583047314413385991120185190266607487972948551521323995997072819) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082E2AtanDown) = N3.frac (63663146169) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-63663146169) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (63663146169 : Int) * (4432585960555189047830803789121121318146418518894209622024955714927093906518413915116404391509903277075855652565942515375902083361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) = N3.frac (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) / (13 : Rat)) = N3.frac (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-9031594349419263343684695618584620221924367773847464317708431530634853583047314413385991120185190266607487972948551521323995997072819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanH0) - (((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) / (13 : Rat))) = N3.frac (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-9031594349419263343684695618584620221924367773847464317708431530634853583047314413385991120185190266607487972948551521323995997072819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (282192367913482268743480394007576998522337394312210555414700997445155474549071006968099211426408474939532305310050478267627584313242965794009 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-141940858816880958893687670367363530043564325715300751956056281840813063128154834998019855337187233617278396804031147209488665580530882086636431413292094721377 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanH0) + (((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) / (13 : Rat))) = N3.frac (-141940858816880958893687670367363530043564325715300751956056281840813063128154834998019855337187233617278396804031147209488665580530882086636431413292094721377) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-7957893271 : Int) * 1099511627776 - (-63663146169 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082E2AtanUp - q11EdgeS005G018082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-141940858816880958893687670367363530043564325715300751956056281840813063128154834998019855337187233617278396804031147209488665580530882086636431413292094721377 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanH0) + (((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G018082E2AtanUp - q11EdgeS005G018082E2AtanDown)) = N3.frac (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082E2AtanSeries.lo = N3.frac (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38d51b569b9db53a
  have hBridge53 : q11EdgeS005G018082E2AtanSeries.hi = N3.frac (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20431a83cee294f0
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanH0) - (((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) / (13 : Rat))) = q11EdgeS005G018082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082E2AtanDown * q11EdgeS005G018082E2AtanH0) + (((-q11EdgeS005G018082E2AtanDown) * q11EdgeS005G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G018082E2AtanUp - q11EdgeS005G018082E2AtanDown)) = q11EdgeS005G018082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_43f9cc24977c530a : q11EdgeS005G018082E2AtanShifted.lo = N3.frac (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bfdd387c9caa036 : q11EdgeS005G018082E2AtanShifted.hi = N3.frac (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanShifted_exact : atanS q11EdgeS005G018082E2AtanReduced = q11EdgeS005G018082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082E2AtanReduced q11EdgeS005G018082E2AtanRatio q11EdgeS005G018082E2AtanIndex q11EdgeS005G018082E2AtanSeries q11EdgeS005G018082E2AtanShifted
    q11EdgeS005G018082E2AtanIndex_exact q11EdgeS005G018082E2AtanRatio_exact q11EdgeS005G018082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082E2AtanSeries.lo = N3.frac (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38d51b569b9db53a
  have hBridge9 : q11EdgeS005G018082E2AtanSeries.hi = N3.frac (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20431a83cee294f0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-141940858816880989934848140850413091826407666548770589413169656183974158745264553965122055734998000108191653708963390558042249686083491525670705870018332062367 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G018082E2AtanSeries.lo) = N3.frac (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-141940858814648908680211735921925688024262211806690504284050827467948765902022694204763722918801214753588000044651870953736859845160636784025740289298097245537 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G018082E2AtanSeries.hi) = N3.frac (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082E2AtanShifted.lo = N3.frac (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43f9cc24977c530a
  have hBridge21 : q11EdgeS005G018082E2AtanShifted.hi = N3.frac (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bfdd387c9caa036
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G018082E2AtanSeries.lo) = q11EdgeS005G018082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G018082E2AtanSeries.hi) = q11EdgeS005G018082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3ac8abf80ec56119 : q11EdgeS005G018082E2AtanPositive.lo = N3.frac (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d6b3c512700f002 : q11EdgeS005G018082E2AtanPositive.hi = N3.frac (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082E2AtanPositive_exact : atanP q11EdgeS005G018082E2AtanMagnitude = q11EdgeS005G018082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082E2AtanMagnitude q11EdgeS005G018082E2AtanReduced q11EdgeS005G018082E2AtanShifted q11EdgeS005G018082E2AtanPositive
    q11EdgeS005G018082E2AtanReduced_exact q11EdgeS005G018082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E2AtanMagnitude = N3.frac (29618741966508794104391) (19645948597950000000000) := by simp only [q11EdgeS005G018082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 19645948597950000000000 < (29618741966508794104391 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G018082E2AtanShifted.lo = N3.frac (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43f9cc24977c530a
  have hBridge24 : q11EdgeS005G018082E2AtanShifted.hi = N3.frac (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bfdd387c9caa036
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (137073244577152736729344443917488938139725756857753772284728759118249128272623014624824131108577192280788869454387576849668940010383342416622464906344895106628256614155311727 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082E2AtanShifted.hi) = N3.frac (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (137073244576939868872642538658167334672237326426602221686174848687738929247745430124795791293031018480011675551814183065364342797377770178807252972118846301678210531170952593 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082E2AtanShifted.lo) = N3.frac (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082E2AtanPositive.lo = N3.frac (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ac8abf80ec56119
  have hBridge46 : q11EdgeS005G018082E2AtanPositive.hi = N3.frac (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d6b3c512700f002
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082E2AtanShifted.hi) = q11EdgeS005G018082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082E2AtanShifted.lo) = q11EdgeS005G018082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082E2AtanValue_exact : atanI q11EdgeS005G018082E2AtanArgument = q11EdgeS005G018082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082E2AtanArgument q11EdgeS005G018082E2AtanMagnitude q11EdgeS005G018082E2AtanPositive q11EdgeS005G018082E2AtanValue
    q11EdgeS005G018082E2AtanMagnitude_exact q11EdgeS005G018082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E2AtanArgument = N3.frac (-29618741966508794104391) (19645948597950000000000) := by simp only [q11EdgeS005G018082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-29618741966508794104391 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082E2AtanPositive.lo = N3.frac (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ac8abf80ec56119
  have hBridge10 : q11EdgeS005G018082E2AtanPositive.hi = N3.frac (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d6b3c512700f002
  have hBridge11 : (-q11EdgeS005G018082E2AtanPositive.hi) = N3.frac (-230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : (-1083164018676 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (-230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179056636276125324810525791887097481980496061811868623066633888482798720822990124159528465729461688256200926949637068272533135373766952686941281783353363987656938475569020928 rfl
  have hInt14 : (-230567596351004526842384343370907892505489735142901368151818510790905865687267888644197083645531070950925392331555075201138197850288818187961141752312417950838115048111233647 : Int) * 1099511627776 < ((-1083164018676 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54990792188448818895417271436075857402993844480210509381421444336074845619944106514625345871840458980087470965483476804625898469263852916371707939287020012343061524430979071 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082E2AtanPositive.hi)) = N3.frac (-1083164018676) 1099511627776 := root129_rdn_cert (-1083164018676 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082E2AtanPositive.lo) = N3.frac (-230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((-1083164018674 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (-230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179059892721740688821168520068348193597971863918960035593300576743622100908188470279465331220542378961679469268782225508350806094532366870804030043214110397729862710651256831 rfl
  have hInt19 : (-230567596350791658984512200969263418319471589395133950856347150828935271000150027480074375997770225996777429370975170680652158647707643224760134648871215117871504016513672593 : Int) * 1099511627776 ≤ (-1083164018674 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54987535742833454884774543254825145785518042373119096854754756075251465534745760394688480380759768274608928646338319568808227748498438732508959679426273602270137289348743168 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082E2AtanPositive.lo)) = N3.frac (-1083164018674) 1099511627776 := root129_rup_cert (-1083164018674 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082E2AtanValue.lo = N3.frac (-270791004669) (274877906944) := by simp only [q11EdgeS005G018082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082E2AtanValue.hi = N3.frac (-541582009337) (549755813888) := by simp only [q11EdgeS005G018082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1083164018676 : Int) * 274877906944 = (-270791004669 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082E2AtanPositive.hi)) = q11EdgeS005G018082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1083164018674 : Int) * 549755813888 = (-541582009337 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082E2AtanPositive.lo)) = q11EdgeS005G018082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082E2 : EV := ⟨⟨((-400504251289 : Rat) / 1099511627776), ((-100126062821 : Rat) / 274877906944)⟩, ⟨((1295414422649 : Rat) / 2199023255552), ((323853605663 : Rat) / 549755813888)⟩, ⟨((-270791004669 : Rat) / 274877906944), ((-541582009337 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082E2AtU_exact : edge q11EdgeS005G018082E2U q11EdgeS005G018082Y = q11EdgeS005G018082E2 := by
  refine q11Edge082_exact q11EdgeS005G018082E2U q11EdgeS005G018082Y q11EdgeS005G018082E2LogArgument q11EdgeS005G018082E2AtanArgument q11EdgeS005G018082E2LogValue q11EdgeS005G018082E2AtanValue q11EdgeS005G018082E2
    q11EdgeS005G018082E2LogArgument_exact q11EdgeS005G018082E2AtanArgument_exact q11EdgeS005G018082E2LogValue_exact q11EdgeS005G018082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082E2U = N3.frac (-29618741966508794104391) (19719906039674818205000) := by simp only [q11EdgeS005G018082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (19719906039674818205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-29618741966508794104391 : Int) * 1 < (0 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082E2LogValue.lo = N3.frac (1295414422649) (1099511627776) := by simp only [q11EdgeS005G018082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082E2LogValue.hi = N3.frac (323853605663) (274877906944) := by simp only [q11EdgeS005G018082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1295414422649 : Int) * (2199023255552 : Int) = (1295414422649 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) = N3.frac (1295414422649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (323853605663 : Int) * (549755813888 : Int) = (323853605663 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) = N3.frac (323853605663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082E2AtanValue.lo = N3.frac (-270791004669) (274877906944) := by simp only [q11EdgeS005G018082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082E2AtanValue.hi = N3.frac (-541582009337) (549755813888) := by simp only [q11EdgeS005G018082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((323853605663 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-225902208225 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) - (1 : Rat)) = N3.frac (-225902208225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-29618741966508794104391 : Int) * (-225902208225 : Int) * (433645319785452660045928569241600 : Int) = (267637568603232623282551522752639 : Int) * 19719906039674818205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) - (1 : Rat))) = N3.frac (267637568603232623282551522752639) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-270791004669 : Int) * (8469635152059622266522042368 : Int) = (-8312415872678769459107109375 : Int) * 3943981207934963641 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.lo) = N3.frac (-8312415872678769459107109375) (8469635152059622266522042368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (433645319785452660045928569241600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((267637568603232623282551522752639 : Int) * 8469635152059622266522042368 + (-8312415872678769459107109375 : Int) * 433645319785452660045928569241600) * (433645319785452660045928569241600 : Int) = (-157958124077920373023732477247361 : Int) * 433645319785452660045928569241600 * 8469635152059622266522042368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.lo)) = N3.frac (-157958124077920373023732477247361) (433645319785452660045928569241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1295414422649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-903608832903 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) - (1 : Rat)) = N3.frac (-903608832903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-29618741966508794104391 : Int) * (-903608832903 : Int) * (43364531978545266004592856924160000 : Int) = (26763756860412118554154678657577073 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) - (1 : Rat))) = N3.frac (26763756860412118554154678657577073) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-541582009337 : Int) * (16939270304119244533044084736 : Int) = (-16624831745326842123529921875 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.hi) = N3.frac (-16624831745326842123529921875) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((26763756860412118554154678657577073 : Int) * 16939270304119244533044084736 + (-16624831745326842123529921875 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (-15795812407624597282081921342422927 : Int) * 43364531978545266004592856924160000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.hi)) = N3.frac (-15795812407624597282081921342422927) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (433645319785452660045928569241600 : Nat) := by decide +kernel
  have hInt79 : (-400504251289 : Int) * 433645319785452660045928569241600 ≤ (-157958124077920373023732477247361 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-157958124077920373023732477247361 : Int) * 1099511627776 < ((-400504251289 : Int)+1) * 433645319785452660045928569241600 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.lo))) = N3.frac (-400504251289) 1099511627776 := root129_rdn_cert (-400504251289 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((-400504251284 : Int)-1) * 43364531978545266004592856924160000 < (-15795812407624597282081921342422927 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-15795812407624597282081921342422927 : Int) * 1099511627776 ≤ (-400504251284 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.hi))) = N3.frac (-400504251284) 1099511627776 := root129_rup_cert (-400504251284 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082E2.g.lo = N3.frac (-400504251289) (1099511627776) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-400504251289 : Int) * 1099511627776 = (-400504251289 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.lo))) = q11EdgeS005G018082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082E2.g.hi = N3.frac (-100126062821) (274877906944) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-400504251284 : Int) * 274877906944 = (-100126062821 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082E2AtanValue.hi))) = q11EdgeS005G018082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082E2.l.lo = N3.frac (1295414422649) (2199023255552) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1295414422649 : Int) * 2199023255552 = (1295414422649 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.lo) = q11EdgeS005G018082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082E2.l.hi = N3.frac (323853605663) (549755813888) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (323853605663 : Int) * 549755813888 = (323853605663 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082E2LogValue.hi) = q11EdgeS005G018082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082E2.a.lo = N3.frac (-270791004669) (274877906944) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-270791004669 : Int) * 274877906944 = (-270791004669 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082E2AtanValue.lo = q11EdgeS005G018082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082E2.a.hi = N3.frac (-541582009337) (549755813888) := by simp only [q11EdgeS005G018082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-541582009337 : Int) * 549755813888 = (-541582009337 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082E2AtanValue.hi = q11EdgeS005G018082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082E2_exact : edge (q11EdgeS005G018082X - 2) q11EdgeS005G018082Y = q11EdgeS005G018082E2 := by
  rw [q11EdgeS005G018082E2U_exact]
  exact q11EdgeS005G018082E2AtU_exact

end Li2Lean.P0.Q11Data
end
