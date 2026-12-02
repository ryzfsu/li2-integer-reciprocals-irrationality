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

def q11EdgeS005G018082P04U : Rat := ((-4968859416915271348141 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082P04LogArgument : Rat := ((410652860218361141113851065532039843624155881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082P04AtanArgument : Rat := ((-4968859416915271348141 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082P04U_exact : q11EdgeS005G018082X - pinnedEdge 4 = q11EdgeS005G018082P04U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (24 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (-4968859416915271348141 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 4) = N3.frac (-4968859416915271348141) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P04U = N3.frac (-4968859416915271348141) (19719906039674818205000) := by simp only [q11EdgeS005G018082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4968859416915271348141 : Int) * 19719906039674818205000 = (-4968859416915271348141 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 4) = q11EdgeS005G018082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P04LogArgument_exact : q11EdgeS005G018082P04U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P04LogArgument := by
  have hBridge1 : q11EdgeS005G018082P04U = N3.frac (-4968859416915271348141) (19719906039674818205000) := by simp only [q11EdgeS005G018082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4968859416915271348141 : Int) * (-4968859416915271348141 : Int) * (388874694213603372713468659599799422025000000 : Int) = (24689563905067570369648565532039843624155881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04U * q11EdgeS005G018082P04U) = N3.frac (24689563905067570369648565532039843624155881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04U ^ 2) = (q11EdgeS005G018082P04U * q11EdgeS005G018082P04U) := pow_two q11EdgeS005G018082P04U
  have hBridge8 : (q11EdgeS005G018082P04U ^ 2) = N3.frac (24689563905067570369648565532039843624155881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24689563905067570369648565532039843624155881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (410652860218361141113851065532039843624155881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P04U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P04LogArgument = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (410652860218361141113851065532039843624155881 : Int) * 388874694213603372713468659599799422025000000 = (410652860218361141113851065532039843624155881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P04U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P04AtanArgument_exact : q11EdgeS005G018082P04U / q11EdgeS005G018082Y = q11EdgeS005G018082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P04U = N3.frac (-4968859416915271348141) (19719906039674818205000) := by simp only [q11EdgeS005G018082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4968859416915271348141 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (-4968859416915271348141 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04U / q11EdgeS005G018082Y) = N3.frac (-4968859416915271348141) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P04AtanArgument = N3.frac (-4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4968859416915271348141 : Int) * 19645948597950000000000 = (-4968859416915271348141 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P04U / q11EdgeS005G018082Y) = q11EdgeS005G018082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P04LogK : Int := 0
def q11EdgeS005G018082P04LogDown : Rat := ((290271906033 : Rat) / 274877906944)
def q11EdgeS005G018082P04LogUp : Rat := ((1161087624133 : Rat) / 1099511627776)
def q11EdgeS005G018082P04LogY : Rat := ((15393999089 : Rat) / 565149812977)
theorem q11EdgeS005G018082P04LogK_exact : logRed q11EdgeS005G018082P04LogArgument = q11EdgeS005G018082P04LogK := by
  have hBridge1 : q11EdgeS005G018082P04LogArgument = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-159501612264089600821184382834865236805493479 : Int) * 410652860218361141113851065532039843624155881 + (168434187825321216034748894006689814285317721 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P04LogArgument.num = (410652860218361141113851065532039843624155881 : Int) ∧ q11EdgeS005G018082P04LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (-159501612264089600821184382834865236805493479) (168434187825321216034748894006689814285317721) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 410652860218361141113851065532039843624155881 := by decide +kernel
  have hInt6 : (410652860218361141113851065532039843624155881 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 410652860218361141113851065532039843624155881 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (410652860218361141113851065532039843624155881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (410652860218361141113851065532039843624155881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P04LogArgument / pow2z (0 : Int)) = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (410652860218361141113851065532039843624155881 : Int) * 3 ≤ (4 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 388874694213603372713468659599799422025000000 ≤ (410652860218361141113851065532039843624155881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 410652860218361141113851065532039843624155881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P04LogDown_exact : rdn (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK) = q11EdgeS005G018082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogArgument = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (410652860218361141113851065532039843624155881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (410652860218361141113851065532039843624155881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK) = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : (1161087624132 : Int) * 388874694213603372713468659599799422025000000 ≤ (410652860218361141113851065532039843624155881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (410652860218361141113851065532039843624155881 : Int) * 1099511627776 < ((1161087624132 : Int)+1) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK)) = N3.frac (1161087624132) 1099511627776 := root129_rdn_cert (1161087624132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P04LogDown = N3.frac (290271906033) (274877906944) := by simp only [q11EdgeS005G018082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1161087624132 : Int) * 274877906944 = (290271906033 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK)) = q11EdgeS005G018082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P04LogUp_exact : rup (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK) = q11EdgeS005G018082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogArgument = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (410652860218361141113851065532039843624155881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (410652860218361141113851065532039843624155881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK) = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : ((1161087624133 : Int)-1) * 388874694213603372713468659599799422025000000 < (410652860218361141113851065532039843624155881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (410652860218361141113851065532039843624155881 : Int) * 1099511627776 ≤ (1161087624133 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK)) = N3.frac (1161087624133) 1099511627776 := root129_rup_cert (1161087624133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P04LogUp = N3.frac (1161087624133) (1099511627776) := by simp only [q11EdgeS005G018082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1161087624133 : Int) * 1099511627776 = (1161087624133 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P04LogArgument / pow2z q11EdgeS005G018082P04LogK)) = q11EdgeS005G018082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P04LogY_exact : logCoordinate q11EdgeS005G018082P04LogDown = q11EdgeS005G018082P04LogY := by
  have hBridge1 : q11EdgeS005G018082P04LogDown = N3.frac (290271906033) (274877906944) := by simp only [q11EdgeS005G018082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((290271906033 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15393999089 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P04LogDown - (1 : Rat)) = N3.frac (15393999089) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((290271906033 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (565149812977 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P04LogDown + (1 : Rat)) = N3.frac (565149812977) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15393999089 : Int) * 274877906944 * (565149812977 : Int) = (15393999089 : Int) * 274877906944 * (565149812977 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P04LogDown - (1 : Rat)) / (q11EdgeS005G018082P04LogDown + (1 : Rat))) = N3.frac (15393999089) (565149812977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P04LogDown = ((q11EdgeS005G018082P04LogDown - (1 : Rat)) / (q11EdgeS005G018082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P04LogDown = N3.frac (15393999089) (565149812977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15393999089 : Int) * 565149812977 = (15393999089 : Int) * 565149812977 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P04LogDown = q11EdgeS005G018082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P04LogH0 : Rat := ((1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596 : Rat) / 1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255)
def q11EdgeS005G018082P04LogH1 : Rat := ((1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021 : Rat) / 5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095)
def q11EdgeS005G018082P04LogH2 : Rat := ((3227356617820908166153573485566076639467229245930003407612124988765317536 : Rat) / 16128230745740228341436602915385909035387773711379481970661632670141535055)
def q11EdgeS005G018082P04LogH3 : Rat := ((10105091425813619890133522485138799668697051167535 : Rat) / 70694819095903235447236540209546327781659486717813)
def q11EdgeS005G018082P04LogH4 : Rat := ((3515470199058888049097108 : Rat) / 31620036799685869682650371)
def q11EdgeS005G018082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P04LogP1 : Rat := ((236975207952132829921 : Rat) / 319394311107938077602529)
def q11EdgeS005G018082P04LogP2 : Rat := ((56157249183956598830606463107371912866241 : Rat) / 102012725968114336864699192221567572556507195841)
def q11EdgeS005G018082P04LogP3 : Rat := ((13307875803387856672998288886634773304558126961252073675596961 : Rat) / 32582284334828744124114349324011937445227825679554509031639661959881889)
def q11EdgeS005G018082P04LogP4 : Rat := ((3153636635908994085286982192784679642867987241008225370509985903721649595957470081 : Rat) / 10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281)
def q11EdgeS005G018082P04LogP5 : Rat := ((747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601 : Rat) / 3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649)
def q11EdgeS005G018082P04LogP6 : Rat := ((177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521 : Rat) / 1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321)
theorem q11EdgeS005G018082P04LogH6_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 6 0 = q11EdgeS005G018082P04LogH6 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P04LogH5_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 5 1 = q11EdgeS005G018082P04LogH5 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (236975207952132829921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 319394311107938077602529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH6)) = q11EdgeS005G018082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 5 0 q11EdgeS005G018082P04LogH6 q11EdgeS005G018082P04LogH5 q11EdgeS005G018082P04LogH6_exact hBridge32
theorem q11EdgeS005G018082P04LogH4_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 4 2 = q11EdgeS005G018082P04LogH4 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH4 = N3.frac (3515470199058888049097108) (31620036799685869682650371) := by simp only [q11EdgeS005G018082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3513337422187318853627819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (236975207952132829921 : Int) * (1 : Int) * (3513337422187318853627819 : Int) = (236975207952132829921 : Int) * 319394311107938077602529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH5) = N3.frac (236975207952132829921) (3513337422187318853627819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3513337422187318853627819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31620036799685869682650371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3513337422187318853627819 + (236975207952132829921 : Int) * 9) * (31620036799685869682650371 : Int) = (3515470199058888049097108 : Int) * 9 * 3513337422187318853627819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH5)) = N3.frac (3515470199058888049097108) (31620036799685869682650371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31620036799685869682650371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31620036799685869682650371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3515470199058888049097108 : Int) * 31620036799685869682650371 = (3515470199058888049097108 : Int) * 31620036799685869682650371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH5)) = q11EdgeS005G018082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 4 1 q11EdgeS005G018082P04LogH5 q11EdgeS005G018082P04LogH4 q11EdgeS005G018082P04LogH5_exact hBridge32
theorem q11EdgeS005G018082P04LogH3_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 3 3 = q11EdgeS005G018082P04LogH3 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH3 = N3.frac (10105091425813619890133522485138799668697051167535) (70694819095903235447236540209546327781659486717813) := by simp only [q11EdgeS005G018082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P04LogH4 = N3.frac (3515470199058888049097108) (31620036799685869682650371) := by simp only [q11EdgeS005G018082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31620036799685869682650371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10099259870843319349605220029935189683094212388259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (236975207952132829921 : Int) * (3515470199058888049097108 : Int) * (10099259870843319349605220029935189683094212388259 : Int) = (833079281471505789757493600515712228976968468 : Int) * 319394311107938077602529 * 31620036799685869682650371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH4) = N3.frac (833079281471505789757493600515712228976968468) (10099259870843319349605220029935189683094212388259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10099259870843319349605220029935189683094212388259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70694819095903235447236540209546327781659486717813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10099259870843319349605220029935189683094212388259 + (833079281471505789757493600515712228976968468 : Int) * 7) * (70694819095903235447236540209546327781659486717813 : Int) = (10105091425813619890133522485138799668697051167535 : Int) * 7 * 10099259870843319349605220029935189683094212388259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH4)) = N3.frac (10105091425813619890133522485138799668697051167535) (70694819095903235447236540209546327781659486717813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70694819095903235447236540209546327781659486717813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70694819095903235447236540209546327781659486717813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10105091425813619890133522485138799668697051167535 : Int) * 70694819095903235447236540209546327781659486717813 = (10105091425813619890133522485138799668697051167535 : Int) * 70694819095903235447236540209546327781659486717813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH4)) = q11EdgeS005G018082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 3 2 q11EdgeS005G018082P04LogH4 q11EdgeS005G018082P04LogH3 q11EdgeS005G018082P04LogH4_exact hBridge32
theorem q11EdgeS005G018082P04LogH2_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 2 4 = q11EdgeS005G018082P04LogH2 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH2 = N3.frac (3227356617820908166153573485566076639467229245930003407612124988765317536) (16128230745740228341436602915385909035387773711379481970661632670141535055) := by simp only [q11EdgeS005G018082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P04LogH3 = N3.frac (10105091425813619890133522485138799668697051167535) (70694819095903235447236540209546327781659486717813) := by simp only [q11EdgeS005G018082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70694819095903235447236540209546327781659486717813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3225646149148045668287320583077181807077554742275896394132326534028307011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (236975207952132829921 : Int) * (10105091425813619890133522485138799668697051167535 : Int) * (3225646149148045668287320583077181807077554742275896394132326534028307011 : Int) = (342093734572499573250580497778966477934900730821402695959690947402105 : Int) * 319394311107938077602529 * 70694819095903235447236540209546327781659486717813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH3) = N3.frac (342093734572499573250580497778966477934900730821402695959690947402105) (3225646149148045668287320583077181807077554742275896394132326534028307011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3225646149148045668287320583077181807077554742275896394132326534028307011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16128230745740228341436602915385909035387773711379481970661632670141535055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3225646149148045668287320583077181807077554742275896394132326534028307011 + (342093734572499573250580497778966477934900730821402695959690947402105 : Int) * 5) * (16128230745740228341436602915385909035387773711379481970661632670141535055 : Int) = (3227356617820908166153573485566076639467229245930003407612124988765317536 : Int) * 5 * 3225646149148045668287320583077181807077554742275896394132326534028307011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH3)) = N3.frac (3227356617820908166153573485566076639467229245930003407612124988765317536) (16128230745740228341436602915385909035387773711379481970661632670141535055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16128230745740228341436602915385909035387773711379481970661632670141535055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16128230745740228341436602915385909035387773711379481970661632670141535055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3227356617820908166153573485566076639467229245930003407612124988765317536 : Int) * 16128230745740228341436602915385909035387773711379481970661632670141535055 = (3227356617820908166153573485566076639467229245930003407612124988765317536 : Int) * 16128230745740228341436602915385909035387773711379481970661632670141535055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH3)) = q11EdgeS005G018082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 2 3 q11EdgeS005G018082P04LogH3 q11EdgeS005G018082P04LogH2 q11EdgeS005G018082P04LogH3_exact hBridge32
theorem q11EdgeS005G018082P04LogH1_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 1 5 = q11EdgeS005G018082P04LogH1 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH1 = N3.frac (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021) (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095) := by simp only [q11EdgeS005G018082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P04LogH2 = N3.frac (3227356617820908166153573485566076639467229245930003407612124988765317536) (16128230745740228341436602915385909035387773711379481970661632670141535055) := by simp only [q11EdgeS005G018082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16128230745740228341436602915385909035387773711379481970661632670141535055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (236975207952132829921 : Int) * (3227356617820908166153573485566076639467229245930003407612124988765317536 : Int) * (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) = (764803505643801791292322023133792916114471417643819084697777710893439636179812069287846794656 : Int) * 319394311107938077602529 * 16128230745740228341436602915385909035387773711379481970661632670141535055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH2) = N3.frac (764803505643801791292322023133792916114471417643819084697777710893439636179812069287846794656) (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 + (764803505643801791292322023133792916114471417643819084697777710893439636179812069287846794656 : Int) * 3) * (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) = (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021 : Int) * 3 * 5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH2)) = N3.frac (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021) (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021 : Int) * 5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 = (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021 : Int) * 5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH2)) = q11EdgeS005G018082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 1 4 q11EdgeS005G018082P04LogH2 q11EdgeS005G018082P04LogH1 q11EdgeS005G018082P04LogH2_exact hBridge32
theorem q11EdgeS005G018082P04LogH0_exact : hsum (q11EdgeS005G018082P04LogY ^ 2) 0 6 = q11EdgeS005G018082P04LogH0 := by
  have hBridge1 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge8 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P04LogH0 = N3.frac (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596) (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255) := by simp only [q11EdgeS005G018082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P04LogH1 = N3.frac (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021) (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095) := by simp only [q11EdgeS005G018082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (236975207952132829921 : Int) * (1717853186314166014431632145375118490883833222934710529903700640553593706892949007993453916846021 : Int) * (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) = (407088616058033473976414769689914437981608031784349142330033166817388449785567510220133539771503541291050789538594341 : Int) * 319394311107938077602529 * 5151265148425566637921019470055954093903156254551200132457008588528100801770307587772498210154095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH1) = N3.frac (407088616058033473976414769689914437981608031784349142330033166817388449785567510220133539771503541291050789538594341) (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 + (407088616058033473976414769689914437981608031784349142330033166817388449785567510220133539771503541291050789538594341 : Int) * 1) * (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) = (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596 : Int) * 1 * 1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH1)) = N3.frac (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596) (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596 : Int) * 1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 = (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596 : Int) * 1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P04LogY ^ 2) * q11EdgeS005G018082P04LogH1)) = q11EdgeS005G018082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 0 5 q11EdgeS005G018082P04LogH1 q11EdgeS005G018082P04LogH0 q11EdgeS005G018082P04LogH1_exact hBridge32
theorem q11EdgeS005G018082P04LogP0_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P04LogP0 := by
  have hBridge1 : q11EdgeS005G018082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P04LogP1_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P04LogP1 := by
  have hBridge1 : q11EdgeS005G018082P04LogP1 = N3.frac (236975207952132829921) (319394311107938077602529) := by simp only [q11EdgeS005G018082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge10 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (236975207952132829921 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 1 * 319394311107938077602529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogP0 * (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (236975207952132829921 : Int) * 319394311107938077602529 = (236975207952132829921 : Int) * 319394311107938077602529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P04LogP0 * (q11EdgeS005G018082P04LogY ^ 2)) = q11EdgeS005G018082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 0 q11EdgeS005G018082P04LogP0 q11EdgeS005G018082P04LogP1 q11EdgeS005G018082P04LogP0_exact hBridge19
theorem q11EdgeS005G018082P04LogP2_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P04LogP2 := by
  have hBridge1 : q11EdgeS005G018082P04LogP2 = N3.frac (56157249183956598830606463107371912866241) (102012725968114336864699192221567572556507195841) := by simp only [q11EdgeS005G018082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P04LogP1 = N3.frac (236975207952132829921) (319394311107938077602529) := by simp only [q11EdgeS005G018082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge10 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge9.trans hBridge8
  have hInt11 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (102012725968114336864699192221567572556507195841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (236975207952132829921 : Int) * (236975207952132829921 : Int) * (102012725968114336864699192221567572556507195841 : Int) = (56157249183956598830606463107371912866241 : Int) * 319394311107938077602529 * 319394311107938077602529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogP1 * (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (56157249183956598830606463107371912866241) (102012725968114336864699192221567572556507195841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102012725968114336864699192221567572556507195841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (102012725968114336864699192221567572556507195841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56157249183956598830606463107371912866241 : Int) * 102012725968114336864699192221567572556507195841 = (56157249183956598830606463107371912866241 : Int) * 102012725968114336864699192221567572556507195841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P04LogP1 * (q11EdgeS005G018082P04LogY ^ 2)) = q11EdgeS005G018082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 1 q11EdgeS005G018082P04LogP1 q11EdgeS005G018082P04LogP2 q11EdgeS005G018082P04LogP1_exact hBridge19
theorem q11EdgeS005G018082P04LogP3_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P04LogP3 := by
  have hBridge1 : q11EdgeS005G018082P04LogP3 = N3.frac (13307875803387856672998288886634773304558126961252073675596961) (32582284334828744124114349324011937445227825679554509031639661959881889) := by simp only [q11EdgeS005G018082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P04LogP2 = N3.frac (56157249183956598830606463107371912866241) (102012725968114336864699192221567572556507195841) := by simp only [q11EdgeS005G018082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge10 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge9.trans hBridge8
  have hInt11 : (102012725968114336864699192221567572556507195841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32582284334828744124114349324011937445227825679554509031639661959881889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (56157249183956598830606463107371912866241 : Int) * (236975207952132829921 : Int) * (32582284334828744124114349324011937445227825679554509031639661959881889 : Int) = (13307875803387856672998288886634773304558126961252073675596961 : Int) * 102012725968114336864699192221567572556507195841 * 319394311107938077602529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogP2 * (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (13307875803387856672998288886634773304558126961252073675596961) (32582284334828744124114349324011937445227825679554509031639661959881889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32582284334828744124114349324011937445227825679554509031639661959881889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32582284334828744124114349324011937445227825679554509031639661959881889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13307875803387856672998288886634773304558126961252073675596961 : Int) * 32582284334828744124114349324011937445227825679554509031639661959881889 = (13307875803387856672998288886634773304558126961252073675596961 : Int) * 32582284334828744124114349324011937445227825679554509031639661959881889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P04LogP2 * (q11EdgeS005G018082P04LogY ^ 2)) = q11EdgeS005G018082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 2 q11EdgeS005G018082P04LogP2 q11EdgeS005G018082P04LogP3 q11EdgeS005G018082P04LogP2_exact hBridge19
theorem q11EdgeS005G018082P04LogP4_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P04LogP4 := by
  have hBridge1 : q11EdgeS005G018082P04LogP4 = N3.frac (3153636635908994085286982192784679642867987241008225370509985903721649595957470081) (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281) := by simp only [q11EdgeS005G018082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P04LogP3 = N3.frac (13307875803387856672998288886634773304558126961252073675596961) (32582284334828744124114349324011937445227825679554509031639661959881889) := by simp only [q11EdgeS005G018082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge10 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge9.trans hBridge8
  have hInt11 : (32582284334828744124114349324011937445227825679554509031639661959881889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13307875803387856672998288886634773304558126961252073675596961 : Int) * (236975207952132829921 : Int) * (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 : Int) = (3153636635908994085286982192784679642867987241008225370509985903721649595957470081 : Int) * 32582284334828744124114349324011937445227825679554509031639661959881889 * 319394311107938077602529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogP3 * (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (3153636635908994085286982192784679642867987241008225370509985903721649595957470081) (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3153636635908994085286982192784679642867987241008225370509985903721649595957470081 : Int) * 10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 = (3153636635908994085286982192784679642867987241008225370509985903721649595957470081 : Int) * 10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P04LogP3 * (q11EdgeS005G018082P04LogY ^ 2)) = q11EdgeS005G018082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 3 q11EdgeS005G018082P04LogP3 q11EdgeS005G018082P04LogP4 q11EdgeS005G018082P04LogP3_exact hBridge19
theorem q11EdgeS005G018082P04LogP5_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P04LogP5 := by
  have hBridge1 : q11EdgeS005G018082P04LogP5 = N3.frac (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601) (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649) := by simp only [q11EdgeS005G018082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P04LogP4 = N3.frac (3153636635908994085286982192784679642867987241008225370509985903721649595957470081) (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281) := by simp only [q11EdgeS005G018082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge10 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge9.trans hBridge8
  have hInt11 : (10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3153636635908994085286982192784679642867987241008225370509985903721649595957470081 : Int) * (236975207952132829921 : Int) * (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 : Int) = (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601 : Int) * 10406596259445589167517211050618089078592234857679192186781835532380001619737995126813127697281 * 319394311107938077602529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogP4 * (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601) (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601 : Int) * 3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 = (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601 : Int) * 3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P04LogP4 * (q11EdgeS005G018082P04LogY ^ 2)) = q11EdgeS005G018082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 4 q11EdgeS005G018082P04LogP4 q11EdgeS005G018082P04LogP5 q11EdgeS005G018082P04LogP4_exact hBridge19
theorem q11EdgeS005G018082P04LogP6_exact : (q11EdgeS005G018082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P04LogP6 := by
  have hBridge1 : q11EdgeS005G018082P04LogP6 = N3.frac (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521) (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321) := by simp only [q11EdgeS005G018082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P04LogP5 = N3.frac (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601) (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649) := by simp only [q11EdgeS005G018082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge10 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge9.trans hBridge8
  have hInt11 : (3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (747333697599998481213231126181208549435338365888579412277738288363341600883800711314613996782219093601 : Int) * (236975207952132829921 : Int) * (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 : Int) = (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521 : Int) * 3323807643264069188778449222635080706115435555994442939639129031297070942519942143630630980390776176154536286952023649 * 319394311107938077602529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P04LogP5 * (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521) (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521 : Int) * 1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 = (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521 : Int) * 1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P04LogP5 * (q11EdgeS005G018082P04LogY ^ 2)) = q11EdgeS005G018082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04LogY ^ 2) 5 q11EdgeS005G018082P04LogP5 q11EdgeS005G018082P04LogP6 q11EdgeS005G018082P04LogP5_exact hBridge19
def q11EdgeS005G018082P04LogPositive : QI := ⟨((59913561095 : Rat) / 1099511627776), ((59913561097 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P04LogPositive_exact : logPos q11EdgeS005G018082P04LogArgument q11EdgeS005G018082P04LogK = q11EdgeS005G018082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P04LogArgument q11EdgeS005G018082P04LogK q11EdgeS005G018082P04LogDown q11EdgeS005G018082P04LogUp q11EdgeS005G018082P04LogY q11EdgeS005G018082P04LogH0 q11EdgeS005G018082P04LogP6 q11EdgeS005G018082P04LogPositive
    q11EdgeS005G018082P04LogDown_exact q11EdgeS005G018082P04LogUp_exact q11EdgeS005G018082P04LogY_exact q11EdgeS005G018082P04LogH0_exact q11EdgeS005G018082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P04LogDown = N3.frac (290271906033) (274877906944) := by simp only [q11EdgeS005G018082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P04LogUp = N3.frac (1161087624133) (1099511627776) := by simp only [q11EdgeS005G018082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P04LogY = N3.frac (15393999089) (565149812977) := by simp only [q11EdgeS005G018082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P04LogH0 = N3.frac (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596) (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255) := by simp only [q11EdgeS005G018082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P04LogP6 = N3.frac (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521) (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321) := by simp only [q11EdgeS005G018082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (290271906033 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (565149812977 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 565149812977 ≤ (15393999089 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15393999089 : Int) * (1645691872031772281919308779974054863965122208249033604263698903658867504997156928607382468833205710737786512830790300596 : Int) * (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) = (25333779178831807086921290530430302019515110201559291589165767438694905138697936706572083763892939604047083096393672698524860157044 : Int) * 565149812977 * 1645284783415714248445332365204364949527140600217249255121368870492050116547371361097162335293434207196495462041251706255 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0) = N3.frac (25333779178831807086921290530430302019515110201559291589165767438694905138697936706572083763892939604047083096393672698524860157044) (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (25333779178831807086921290530430302019515110201559291589165767438694905138697936706572083763892939604047083096393672698524860157044 : Int) * (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) = (50667558357663614173842581060860604039030220403118583178331534877389810277395873413144167527785879208094166192787345397049720314088 : Int) * 1 * 929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) = N3.frac (50667558357663614173842581060860604039030220403118583178331534877389810277395873413144167527785879208094166192787345397049720314088) (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (599966009892001226208948695627652919417808312667444671168548262300297047086545218669653996838888774401313272051738402126781444826700206915383891099181617 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15393999089 : Int) * (177099558398395991676402457068490721111764972397235990076132221963270496009953238436047579962739892545460003931559712435521 : Int) * (599966009892001226208948695627652919417808312667444671168548262300297047086545218669653996838888774401313272051738402126781444826700206915383891099181617 : Int) = (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * 565149812977 * 1061605252475626576940737848031969338937998741694741819241347469299875781575180954091341367537512793717718289870947763710599057372498830208321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) = N3.frac (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369) (599966009892001226208948695627652919417808312667444671168548262300297047086545218669653996838888774401313272051738402126781444826700206915383891099181617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (565149812977 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (15393999089 : Int) * (15393999089 : Int) * (319394311107938077602529 : Int) = (236975207952132829921 : Int) * 565149812977 * 565149812977 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) = N3.frac (236975207952132829921) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082P04LogY ^ 2) = (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogY) := pow_two q11EdgeS005G018082P04LogY
  have hBridge38 : (q11EdgeS005G018082P04LogY ^ 2) = N3.frac (236975207952132829921) (319394311107938077602529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 319394311107938077602529 - (236975207952132829921 : Int) * 1) * (319394311107938077602529 : Int) = (319157335899985944772608 : Int) * 1 * 319394311107938077602529 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2)) = N3.frac (319157335899985944772608) (319394311107938077602529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (599966009892001226208948695627652919417808312667444671168548262300297047086545218669653996838888774401313272051738402126781444826700206915383891099181617 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (319394311107938077602529 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (599520863986098349373599526062832831002314458380887648135954180820656433460999240115944806569632105302591205943598939297564158986545484137695020668944384 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (319157335899985944772608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * 319394311107938077602529 * (599520863986098349373599526062832831002314458380887648135954180820656433460999240115944806569632105302591205943598939297564158986545484137695020668944384 : Int) = (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * 599966009892001226208948695627652919417808312667444671168548262300297047086545218669653996838888774401313272051738402126781444826700206915383891099181617 * (319157335899985944772608 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))) = N3.frac (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369) (599520863986098349373599526062832831002314458380887648135954180820656433460999240115944806569632105302591205943598939297564158986545484137695020668944384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (599520863986098349373599526062832831002314458380887648135954180820656433460999240115944806569632105302591205943598939297564158986545484137695020668944384 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * (299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 : Int) = (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * 1 * 599520863986098349373599526062832831002314458380887648135954180820656433460999240115944806569632105302591205943598939297564158986545484137695020668944384 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2)))) = N3.frac (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369) (299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1161087624133 : Int) * 274877906944 - (290271906033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082P04LogUp - q11EdgeS005G018082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1161087624132 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (290271906033 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1161087624132 : Int) = (1 : Int) * 1099511627776 * (290271906033 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082P04LogUp - q11EdgeS005G018082P04LogDown) / q11EdgeS005G018082P04LogDown) = N3.frac (1) (1161087624132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((50667558357663614173842581060860604039030220403118583178331534877389810277395873413144167527785879208094166192787345397049720314088 : Int) * 299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 - (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * 929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135) * (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) = (2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699 : Int) * 929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 * 299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) = N3.frac (2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699) (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699 : Int) * 1 + (0 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) * (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) = (2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogK : Rat) * L2.lo)) = N3.frac (2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699) (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((50667558357663614173842581060860604039030220403118583178331534877389810277395873413144167527785879208094166192787345397049720314088 : Int) * 299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 + (2726270440647210194927791006909707771399463052265160977349992465546131807037798287417116230707072559788769191608366631581512245240369 : Int) * 929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135) * (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) = (2695153823664831051122328496906957721274159211984796451545564998429277007617788899410088417026737758300199882301883396325601614987810784179992102381144469 : Int) * 929832387641294858751753699203851913609317554798361942101234176594811857332057977685027227316492908613153677862442604448995391071135 * 299760431993049174686799763031416415501157229190443824067977090410328216730499620057972403284816052651295602971799469648782079493272742068847510334472192 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) = N3.frac (2695153823664831051122328496906957721274159211984796451545564998429277007617788899410088417026737758300199882301883396325601614987810784179992102381144469) (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1161087624132 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2695153823664831051122328496906957721274159211984796451545564998429277007617788899410088417026737758300199882301883396325601614987810784179992102381144469 : Int) * 1161087624132 + (1 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) * (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) = (2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 * 1161087624132 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogUp - q11EdgeS005G018082P04LogDown) / q11EdgeS005G018082P04LogDown)) = N3.frac (2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709) (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709 : Int) * 1 + (0 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) * (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Int) = (2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogUp - q11EdgeS005G018082P04LogDown) / q11EdgeS005G018082P04LogDown)) + ((q11EdgeS005G018082P04LogK : Rat) * L2.hi)) = N3.frac (2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709) (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Nat) := by decide +kernel
  have hInt113 : (59913561095 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 ≤ (2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2695153823664831050222659251493378356947988179704592886983742191181773885092291385779864920704264323452551526168549451595307781757049795758093061451822699 : Int) * 1099511627776 < ((59913561095 : Int)+1) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogK : Rat) * L2.lo))) = N3.frac (59913561095) 1099511627776 := root129_rdn_cert (59913561095 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 : Nat) := by decide +kernel
  have hInt117 : ((59913561097 : Int)-1) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 < (2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2695153823707429447876258694212896084161919907517372837878766624196699368254719092162239956509757382088934761063583788451908923497522776763514824883554709 : Int) * 1099511627776 ≤ (59913561097 : Int) * 49460471278853113823321960900183708557690942816423230971216219917704155760532437309565446541994648687463774490346912492049043116390002441359839205187911680 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogUp - q11EdgeS005G018082P04LogDown) / q11EdgeS005G018082P04LogDown)) + ((q11EdgeS005G018082P04LogK : Rat) * L2.hi))) = N3.frac (59913561097) 1099511627776 := root129_rup_cert (59913561097 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082P04LogPositive.lo = N3.frac (59913561095) (1099511627776) := by simp only [q11EdgeS005G018082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082P04LogPositive.hi = N3.frac (59913561097) (1099511627776) := by simp only [q11EdgeS005G018082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (59913561095 : Int) * 1099511627776 = (59913561095 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogK : Rat) * L2.lo))) = q11EdgeS005G018082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (59913561097 : Int) * 1099511627776 = (59913561097 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P04LogY * q11EdgeS005G018082P04LogP6) / ((1 : Rat) - (q11EdgeS005G018082P04LogY ^ 2))))) + ((q11EdgeS005G018082P04LogUp - q11EdgeS005G018082P04LogDown) / q11EdgeS005G018082P04LogDown)) + ((q11EdgeS005G018082P04LogK : Rat) * L2.hi))) = q11EdgeS005G018082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082P04LogValue : QI := ⟨((59913561095 : Rat) / 1099511627776), ((59913561097 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P04LogValue_exact : logI q11EdgeS005G018082P04LogArgument = q11EdgeS005G018082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P04LogArgument q11EdgeS005G018082P04LogK q11EdgeS005G018082P04LogPositive q11EdgeS005G018082P04LogValue q11EdgeS005G018082P04LogK_exact q11EdgeS005G018082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P04LogArgument = N3.frac (410652860218361141113851065532039843624155881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (410652860218361141113851065532039843624155881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P04LogPositive.lo = N3.frac (59913561095) (1099511627776) := by simp only [q11EdgeS005G018082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P04LogPositive.hi = N3.frac (59913561097) (1099511627776) := by simp only [q11EdgeS005G018082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P04LogValue.lo = N3.frac (59913561095) (1099511627776) := by simp only [q11EdgeS005G018082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P04LogValue.hi = N3.frac (59913561097) (1099511627776) := by simp only [q11EdgeS005G018082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (59913561095 : Int) * 1099511627776 = (59913561095 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P04LogPositive.lo = q11EdgeS005G018082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (59913561097 : Int) * 1099511627776 = (59913561097 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P04LogPositive.hi = q11EdgeS005G018082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P04AtanMagnitude : Rat := ((4968859416915271348141 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P04AtanReduced : Rat := ((4968859416915271348141 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P04AtanRatio : Rat := ((229489069711085392564 : Rat) / 83552653808715271348141)
def q11EdgeS005G018082P04AtanDown : Rat := ((3019962731 : Rat) / 1099511627776)
def q11EdgeS005G018082P04AtanUp : Rat := ((754990683 : Rat) / 274877906944)
def q11EdgeS005G018082P04AtanIndex : Nat := 1
theorem q11EdgeS005G018082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P04AtanArgument = q11EdgeS005G018082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P04AtanArgument = N3.frac (-4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4968859416915271348141 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P04AtanArgument) = N3.frac (4968859416915271348141) (19645948597950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4968859416915271348141) (19645948597950000000000))
  have hBridge8 : q11EdgeS005G018082P04AtanMagnitude = N3.frac (4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4968859416915271348141 : Int) * 19645948597950000000000 = (4968859416915271348141 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P04AtanArgument) = q11EdgeS005G018082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P04AtanMagnitude = q11EdgeS005G018082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P04AtanMagnitude = N3.frac (4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4968859416915271348141 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P04AtanReduced = N3.frac (4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4968859416915271348141 : Int) * 19645948597950000000000 = (4968859416915271348141 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P04AtanMagnitude = q11EdgeS005G018082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P04AtanIndex_exact : atIdx q11EdgeS005G018082P04AtanReduced = q11EdgeS005G018082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P04AtanReduced = N3.frac (4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 19645948597950000000000 ≤ (4968859416915271348141 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4968859416915271348141 : Int) * 8 < (3 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G018082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G018082P04AtanIndex]
theorem q11EdgeS005G018082P04AtanRatio_exact : (q11EdgeS005G018082P04AtanReduced - (q11EdgeS005G018082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P04AtanReduced * ((q11EdgeS005G018082P04AtanIndex : Rat) / 4)) = q11EdgeS005G018082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P04AtanReduced = N3.frac (4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G018082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G018082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4968859416915271348141 : Int) * 4 - (1 : Int) * 19645948597950000000000) * (19645948597950000000000 : Int) = (57372267427771348141 : Int) * 19645948597950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P04AtanReduced - ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (57372267427771348141) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (78583794391800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4968859416915271348141 : Int) * (1 : Int) * (78583794391800000000000 : Int) = (4968859416915271348141 : Int) * 19645948597950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P04AtanReduced * ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4968859416915271348141) (78583794391800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (78583794391800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (78583794391800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 78583794391800000000000 + (4968859416915271348141 : Int) * 1) * (78583794391800000000000 : Int) = (83552653808715271348141 : Int) * 1 * 78583794391800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P04AtanReduced * ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (83552653808715271348141) (78583794391800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (78583794391800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83552653808715271348141 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83552653808715271348141 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (57372267427771348141 : Int) * 78583794391800000000000 * (83552653808715271348141 : Int) = (229489069711085392564 : Int) * 19645948597950000000000 * (83552653808715271348141 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P04AtanReduced - ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P04AtanReduced * ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (229489069711085392564) (83552653808715271348141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P04AtanRatio = N3.frac (229489069711085392564) (83552653808715271348141) := by simp only [q11EdgeS005G018082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (83552653808715271348141 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (83552653808715271348141 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (229489069711085392564 : Int) * 83552653808715271348141 = (229489069711085392564 : Int) * 83552653808715271348141 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P04AtanReduced - ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P04AtanReduced * ((q11EdgeS005G018082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P04AtanDown_exact : rdn q11EdgeS005G018082P04AtanRatio = q11EdgeS005G018082P04AtanDown := by
  have hBridge1 : q11EdgeS005G018082P04AtanRatio = N3.frac (229489069711085392564) (83552653808715271348141) := by simp only [q11EdgeS005G018082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (83552653808715271348141 : Nat) := by decide +kernel
  have hInt3 : (3019962731 : Int) * 83552653808715271348141 ≤ (229489069711085392564 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (229489069711085392564 : Int) * 1099511627776 < ((3019962731 : Int)+1) * 83552653808715271348141 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P04AtanRatio) = N3.frac (3019962731) 1099511627776 := root129_rdn_cert (3019962731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3019962731 : Int) * 1099511627776 = (3019962731 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P04AtanRatio) = q11EdgeS005G018082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P04AtanUp_exact : rup q11EdgeS005G018082P04AtanRatio = q11EdgeS005G018082P04AtanUp := by
  have hBridge1 : q11EdgeS005G018082P04AtanRatio = N3.frac (229489069711085392564) (83552653808715271348141) := by simp only [q11EdgeS005G018082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (83552653808715271348141 : Nat) := by decide +kernel
  have hInt3 : ((3019962732 : Int)-1) * 83552653808715271348141 < (229489069711085392564 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (229489069711085392564 : Int) * 1099511627776 ≤ (3019962732 : Int) * 83552653808715271348141 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P04AtanRatio) = N3.frac (3019962732) 1099511627776 := root129_rup_cert (3019962732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P04AtanUp = N3.frac (754990683) (274877906944) := by simp only [q11EdgeS005G018082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3019962732 : Int) * 274877906944 = (754990683 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P04AtanRatio) = q11EdgeS005G018082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P04AtanH0 : Rat := ((8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G018082P04AtanH1 : Rat := ((2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G018082P04AtanH2 : Rat := ((1224418418000614620047038949419939002974774019368565222558307692657467906893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G018082P04AtanH3 : Rat := ((144687813128651358012880980983583611109414261842575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G018082P04AtanH4 : Rat := ((13298101934186851260962687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P04AtanP1 : Rat := ((9120174896628978361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P04AtanP2 : Rat := ((83177590145101396132634464690606246321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P04AtanP3 : Rat := ((758594169603447654704799959533981658930786446523344859881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P04AtanP4 : Rat := ((6918511502346468892950125407449154402085542858757603340612601345581726035041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P04AtanP5 : Rat := ((63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P04AtanP6 : Rat := ((575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P04AtanH6_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 6 0 = q11EdgeS005G018082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P04AtanH5_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 5 1 = q11EdgeS005G018082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9120174896628978361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH6)) = q11EdgeS005G018082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P04AtanDown ^ 2) 5 0 q11EdgeS005G018082P04AtanH6 q11EdgeS005G018082P04AtanH5 q11EdgeS005G018082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d4f36c635839c00a : q11EdgeS005G018082P04AtanH4 = N3.frac (13298101934186851260962687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanH4_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 4 2 = q11EdgeS005G018082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH4 = N3.frac (13298101934186851260962687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4f36c635839c00a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9120174896628978361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9120174896628978361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH5) = N3.frac (-9120174896628978361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9120174896628978361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298101934186851260962687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH5)) = N3.frac (13298101934186851260962687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298101934186851260962687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298101934186851260962687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH5)) = q11EdgeS005G018082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P04AtanDown ^ 2) 4 1 q11EdgeS005G018082P04AtanH5 q11EdgeS005G018082P04AtanH4 q11EdgeS005G018082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_652e85ec9f1b6171 : q11EdgeS005G018082P04AtanH3 = N3.frac (144687813128651358012880980983583611109414261842575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanH3_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 3 3 = q11EdgeS005G018082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH3 = N3.frac (144687813128651358012880980983583611109414261842575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_652e85ec9f1b6171
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P04AtanH4 = N3.frac (13298101934186851260962687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4f36c635839c00a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9120174896628978361 : Int) * (13298101934186851260962687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-121281015432984183402493618343976646151416007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH4) = N3.frac (-121281015432984183402493618343976646151416007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-121281015432984183402493618343976646151416007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687813128651358012880980983583611109414261842575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH4)) = N3.frac (144687813128651358012880980983583611109414261842575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687813128651358012880980983583611109414261842575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687813128651358012880980983583611109414261842575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH4)) = q11EdgeS005G018082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P04AtanDown ^ 2) 3 2 q11EdgeS005G018082P04AtanH4 q11EdgeS005G018082P04AtanH3 q11EdgeS005G018082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8abd6cefbf0b8fa : q11EdgeS005G018082P04AtanH2 = N3.frac (1224418418000614620047038949419939002974774019368565222558307692657467906893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanH2_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 2 4 = q11EdgeS005G018082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH2 = N3.frac (1224418418000614620047038949419939002974774019368565222558307692657467906893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8abd6cefbf0b8fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P04AtanH3 = N3.frac (144687813128651358012880980983583611109414261842575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_652e85ec9f1b6171
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9120174896628978361 : Int) * (144687813128651358012880980983583611109414261842575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1319578161144070837243718980705698734464233247743083993080967663519575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH3) = N3.frac (-1319578161144070837243718980705698734464233247743083993080967663519575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1319578161144070837243718980705698734464233247743083993080967663519575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224418418000614620047038949419939002974774019368565222558307692657467906893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH3)) = N3.frac (1224418418000614620047038949419939002974774019368565222558307692657467906893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224418418000614620047038949419939002974774019368565222558307692657467906893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224418418000614620047038949419939002974774019368565222558307692657467906893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH3)) = q11EdgeS005G018082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P04AtanDown ^ 2) 2 3 q11EdgeS005G018082P04AtanH3 q11EdgeS005G018082P04AtanH2 q11EdgeS005G018082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c9ce285ab2d879e : q11EdgeS005G018082P04AtanH1 = N3.frac (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanH1_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 1 5 = q11EdgeS005G018082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH1 = N3.frac (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c9ce285ab2d879e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P04AtanH2 = N3.frac (1224418418000614620047038949419939002974774019368565222558307692657467906893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8abd6cefbf0b8fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9120174896628978361 : Int) * (1224418418000614620047038949419939002974774019368565222558307692657467906893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11166910118819372660055822446343765758091118467529253801362753123424646930832589856615659742373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH2) = N3.frac (-11166910118819372660055822446343765758091118467529253801362753123424646930832589856615659742373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11166910118819372660055822446343765758091118467529253801362753123424646930832589856615659742373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH2)) = N3.frac (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH2)) = q11EdgeS005G018082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P04AtanDown ^ 2) 1 4 q11EdgeS005G018082P04AtanH2 q11EdgeS005G018082P04AtanH1 q11EdgeS005G018082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98ed8f053d521dcf : q11EdgeS005G018082P04AtanH0 = N3.frac (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanH0_exact : hsum (-q11EdgeS005G018082P04AtanDown ^ 2) 0 6 = q11EdgeS005G018082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge8 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (-9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P04AtanH0 = N3.frac (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98ed8f053d521dcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P04AtanH1 = N3.frac (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c9ce285ab2d879e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9120174896628978361 : Int) * (2467053859578532325793590014803386348600365632203466420035031694281540358629709002686664594752002907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22499962678759763151323622343789282824111159058035656227526552626143022932637765333414381565446033151504266661912095427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH1) = N3.frac (-22499962678759763151323622343789282824111159058035656227526552626143022932637765333414381565446033151504266661912095427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22499962678759763151323622343789282824111159058035656227526552626143022932637765333414381565446033151504266661912095427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH1)) = N3.frac (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P04AtanDown ^ 2)) * q11EdgeS005G018082P04AtanH1)) = q11EdgeS005G018082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P04AtanDown ^ 2) 0 5 q11EdgeS005G018082P04AtanH1 q11EdgeS005G018082P04AtanH0 q11EdgeS005G018082P04AtanH1_exact hBridge33
theorem q11EdgeS005G018082P04AtanP0_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ed43b756d3acb054 : q11EdgeS005G018082P04AtanP1 = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanP1_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP1 = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed43b756d3acb054
  have hBridge2 : q11EdgeS005G018082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge10 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9120174896628978361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P04AtanP0 * (q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9120174896628978361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9120174896628978361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P04AtanP0 * (q11EdgeS005G018082P04AtanDown ^ 2)) = q11EdgeS005G018082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04AtanDown ^ 2) 0 q11EdgeS005G018082P04AtanP0 q11EdgeS005G018082P04AtanP1 q11EdgeS005G018082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_60646a246e0e941c : q11EdgeS005G018082P04AtanP2 = N3.frac (83177590145101396132634464690606246321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanP2_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP2 = N3.frac (83177590145101396132634464690606246321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60646a246e0e941c
  have hBridge2 : q11EdgeS005G018082P04AtanP1 = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed43b756d3acb054
  have hBridge3 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge10 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9120174896628978361 : Int) * (9120174896628978361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (83177590145101396132634464690606246321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P04AtanP1 * (q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (83177590145101396132634464690606246321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83177590145101396132634464690606246321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (83177590145101396132634464690606246321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P04AtanP1 * (q11EdgeS005G018082P04AtanDown ^ 2)) = q11EdgeS005G018082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04AtanDown ^ 2) 1 q11EdgeS005G018082P04AtanP1 q11EdgeS005G018082P04AtanP2 q11EdgeS005G018082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9af4f995c7a747c3 : q11EdgeS005G018082P04AtanP3 = N3.frac (758594169603447654704799959533981658930786446523344859881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanP3_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP3 = N3.frac (758594169603447654704799959533981658930786446523344859881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9af4f995c7a747c3
  have hBridge2 : q11EdgeS005G018082P04AtanP2 = N3.frac (83177590145101396132634464690606246321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60646a246e0e941c
  have hBridge3 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge10 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83177590145101396132634464690606246321 : Int) * (9120174896628978361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (758594169603447654704799959533981658930786446523344859881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P04AtanP2 * (q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (758594169603447654704799959533981658930786446523344859881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (758594169603447654704799959533981658930786446523344859881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (758594169603447654704799959533981658930786446523344859881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P04AtanP2 * (q11EdgeS005G018082P04AtanDown ^ 2)) = q11EdgeS005G018082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04AtanDown ^ 2) 2 q11EdgeS005G018082P04AtanP2 q11EdgeS005G018082P04AtanP3 q11EdgeS005G018082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_91c67b733bb87b01 : q11EdgeS005G018082P04AtanP4 = N3.frac (6918511502346468892950125407449154402085542858757603340612601345581726035041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanP4_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP4 = N3.frac (6918511502346468892950125407449154402085542858757603340612601345581726035041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91c67b733bb87b01
  have hBridge2 : q11EdgeS005G018082P04AtanP3 = N3.frac (758594169603447654704799959533981658930786446523344859881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9af4f995c7a747c3
  have hBridge3 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge10 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (758594169603447654704799959533981658930786446523344859881 : Int) * (9120174896628978361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6918511502346468892950125407449154402085542858757603340612601345581726035041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P04AtanP3 * (q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (6918511502346468892950125407449154402085542858757603340612601345581726035041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6918511502346468892950125407449154402085542858757603340612601345581726035041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6918511502346468892950125407449154402085542858757603340612601345581726035041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P04AtanP3 * (q11EdgeS005G018082P04AtanDown ^ 2)) = q11EdgeS005G018082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04AtanDown ^ 2) 3 q11EdgeS005G018082P04AtanP3 q11EdgeS005G018082P04AtanP4 q11EdgeS005G018082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a8b0cf90e7cf13f5 : q11EdgeS005G018082P04AtanP5 = N3.frac (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanP5_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP5 = N3.frac (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8b0cf90e7cf13f5
  have hBridge2 : q11EdgeS005G018082P04AtanP4 = N3.frac (6918511502346468892950125407449154402085542858757603340612601345581726035041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91c67b733bb87b01
  have hBridge3 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge10 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6918511502346468892950125407449154402085542858757603340612601345581726035041 : Int) * (9120174896628978361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P04AtanP4 * (q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P04AtanP4 * (q11EdgeS005G018082P04AtanDown ^ 2)) = q11EdgeS005G018082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04AtanDown ^ 2) 4 q11EdgeS005G018082P04AtanP4 q11EdgeS005G018082P04AtanP5 q11EdgeS005G018082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea6c606f29969423 : q11EdgeS005G018082P04AtanP6 = N3.frac (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanP6_exact : (q11EdgeS005G018082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P04AtanP6 = N3.frac (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea6c606f29969423
  have hBridge2 : q11EdgeS005G018082P04AtanP5 = N3.frac (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8b0cf90e7cf13f5
  have hBridge3 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3019962731 : Int) * (3019962731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9120174896628978361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P04AtanDown ^ 2) = (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanDown) := pow_two q11EdgeS005G018082P04AtanDown
  have hBridge10 : (q11EdgeS005G018082P04AtanDown ^ 2) = N3.frac (9120174896628978361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63098034925739104717034174779494803707850284351632867465277395898696917031420933163807116747801 : Int) * (9120174896628978361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P04AtanP5 * (q11EdgeS005G018082P04AtanDown ^ 2)) = N3.frac (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P04AtanP5 * (q11EdgeS005G018082P04AtanDown ^ 2)) = q11EdgeS005G018082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P04AtanDown ^ 2) 5 q11EdgeS005G018082P04AtanP5 q11EdgeS005G018082P04AtanP6 q11EdgeS005G018082P04AtanP5_exact hBridge19
def q11EdgeS005G018082P04AtanSeries : QI := ⟨((424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749 : Rat) / (45045 * 2 ^ 520)), ((424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G018082P04AtanShifted : QI := ⟨((3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082P04AtanPositive : QI := ⟨((3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082P04AtanValue : QI := ⟨((-272376843803 : Rat) / 1099511627776), ((-272376843801 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8a67dfa48e599e25 : q11EdgeS005G018082P04AtanSeries.lo = N3.frac (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06458d9d53059f13 : q11EdgeS005G018082P04AtanSeries.hi = N3.frac (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanSeries_exact : atser q11EdgeS005G018082P04AtanRatio = q11EdgeS005G018082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P04AtanRatio q11EdgeS005G018082P04AtanDown q11EdgeS005G018082P04AtanUp q11EdgeS005G018082P04AtanH0 q11EdgeS005G018082P04AtanP6 q11EdgeS005G018082P04AtanSeries
    q11EdgeS005G018082P04AtanDown_exact q11EdgeS005G018082P04AtanUp_exact q11EdgeS005G018082P04AtanH0_exact q11EdgeS005G018082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P04AtanDown = N3.frac (3019962731) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P04AtanUp = N3.frac (754990683) (274877906944) := by simp only [q11EdgeS005G018082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P04AtanH0 = N3.frac (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98ed8f053d521dcf
  have hBridge7 : q11EdgeS005G018082P04AtanP6 = N3.frac (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea6c606f29969423
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3019962731 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3019962731 : Int) * (8947473327608459503394608607368092355269606460994201436302007143860717867265422101626387734734112139892252986618908152452413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (27021035985994101060574485980583450911480222969239293544738732034955123414047379631895385445052532856849262375212544320318353511019903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanH0) = N3.frac (27021035985994101060574485980583450911480222969239293544738732034955123414047379631895385445052532856849262375212544320318353511019903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3019962731 : Int) * (575465114156344305675722403196552368372578059514404109150192046403589382705270546759623645991897788215863523334161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) = N3.frac (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) / (13 : Rat)) = N3.frac (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((27021035985994101060574485980583450911480222969239293544738732034955123414047379631895385445052532856849262375212544320318353511019903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanH0) - ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) / (13 : Rat))) = N3.frac (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((27021035985994101060574485980583450911480222969239293544738732034955123414047379631895385445052532856849262375212544320318353511019903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1737883197742820310344753429155343420174968862121800367306836061631462520397213008486056226481868848373238823451515079153691 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (424663564990656006620815809127881563873924855479471029086045745586420217458676141919368446252914012386203944727531657570274525505574827682028354836574736811379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanH0) + ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) / (13 : Rat))) = N3.frac (424663564990656006620815809127881563873924855479471029086045745586420217458676141919368446252914012386203944727531657570274525505574827682028354836574736811379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((754990683 : Int) * 1099511627776 - (3019962731 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082P04AtanUp - q11EdgeS005G018082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((424663564990656006620815809127881563873924855479471029086045745586420217458676141919368446252914012386203944727531657570274525505574827682028354836574736811379 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanH0) + ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P04AtanUp - q11EdgeS005G018082P04AtanDown)) = N3.frac (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082P04AtanSeries.lo = N3.frac (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a67dfa48e599e25
  have hBridge52 : q11EdgeS005G018082P04AtanSeries.hi = N3.frac (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06458d9d53059f13
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanH0) - ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) / (13 : Rat))) = q11EdgeS005G018082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanH0) + ((q11EdgeS005G018082P04AtanDown * q11EdgeS005G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P04AtanUp - q11EdgeS005G018082P04AtanDown)) = q11EdgeS005G018082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00ba837095f8a064 : q11EdgeS005G018082P04AtanShifted.lo = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be124d376af8e23b : q11EdgeS005G018082P04AtanShifted.hi = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanShifted_exact : atanS q11EdgeS005G018082P04AtanReduced = q11EdgeS005G018082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P04AtanReduced q11EdgeS005G018082P04AtanRatio q11EdgeS005G018082P04AtanIndex q11EdgeS005G018082P04AtanSeries q11EdgeS005G018082P04AtanShifted
    q11EdgeS005G018082P04AtanIndex_exact q11EdgeS005G018082P04AtanRatio_exact q11EdgeS005G018082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P04AtanSeries.lo = N3.frac (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a67dfa48e599e25
  have hBridge9 : q11EdgeS005G018082P04AtanSeries.hi = N3.frac (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06458d9d53059f13
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (424663564990656006620815809127869520343364497734720339944781699056518404924461637842823009879006906350937592041382849200625006154455601136981835837076201732749 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G018082P04AtanSeries.lo) = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (424663565131275170069799679190465611089958031721916632422389371076870942705001011894504788611233200798698940568426061682638286833900281746501895648196577789299 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G018082P04AtanSeries.hi) = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P04AtanShifted.lo = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ba837095f8a064
  have hBridge21 : q11EdgeS005G018082P04AtanShifted.hi = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be124d376af8e23b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G018082P04AtanSeries.lo) = q11EdgeS005G018082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G018082P04AtanSeries.hi) = q11EdgeS005G018082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c82bb74271241ed9 : q11EdgeS005G018082P04AtanPositive.lo = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_810038ae3f87721a : q11EdgeS005G018082P04AtanPositive.hi = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P04AtanPositive_exact : atanP q11EdgeS005G018082P04AtanMagnitude = q11EdgeS005G018082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P04AtanMagnitude q11EdgeS005G018082P04AtanReduced q11EdgeS005G018082P04AtanShifted q11EdgeS005G018082P04AtanPositive
    q11EdgeS005G018082P04AtanReduced_exact q11EdgeS005G018082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P04AtanMagnitude = N3.frac (4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4968859416915271348141 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P04AtanShifted.lo = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ba837095f8a064
  have hBridge10 : q11EdgeS005G018082P04AtanShifted.hi = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be124d376af8e23b
  have hBridge11 : q11EdgeS005G018082P04AtanPositive.lo = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c82bb74271241ed9
  have hBridge12 : q11EdgeS005G018082P04AtanPositive.hi = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_810038ae3f87721a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P04AtanShifted.lo = q11EdgeS005G018082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P04AtanShifted.hi = q11EdgeS005G018082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P04AtanValue_exact : atanI q11EdgeS005G018082P04AtanArgument = q11EdgeS005G018082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P04AtanArgument q11EdgeS005G018082P04AtanMagnitude q11EdgeS005G018082P04AtanPositive q11EdgeS005G018082P04AtanValue
    q11EdgeS005G018082P04AtanMagnitude_exact q11EdgeS005G018082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P04AtanArgument = N3.frac (-4968859416915271348141) (19645948597950000000000) := by simp only [q11EdgeS005G018082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4968859416915271348141 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P04AtanPositive.lo = N3.frac (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c82bb74271241ed9
  have hBridge10 : q11EdgeS005G018082P04AtanPositive.hi = N3.frac (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_810038ae3f87721a
  have hBridge11 : (-q11EdgeS005G018082P04AtanPositive.hi) = N3.frac (-3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-272376843803 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2809703956930154980650318244104094687463872503180428486208140237234775180326110941475441248057891506593724512811873437493245010148346136161556665230306699272393453416210235392 rfl
  have hInt14 : (-3652706519930420962343083367413192733114185495897486404880293507273713367704678147023368755396584044966152935843496332078061488062197064336482558125795536181403745537616129283 : Int) * 1099511627776 < ((-272376843803 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11935284036338016072824094745255825693695991593220556858019345730354259505578745590996248882824143769292444555840720902367774121962594616847161687296037492727606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P04AtanPositive.hi)) = N3.frac (-272376843803) 1099511627776 := root129_rdn_cert (-272376843803 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P04AtanPositive.lo) = N3.frac (-3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-272376843801 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2809703989354726480683306070006293588314250818125118442647546093306191525910917502011590388824826642904803986964144864923076214850202621918532773809881957883924862352937189375 rfl
  have hInt19 : (-3652706519917010473856010548593843500883240551946659984101112085505972380885724348674875697055712833788744522191015402425755351642321544025145829098946970862620233698286097149 : Int) * 1099511627776 ≤ (-272376843801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11935284003913444572791106919353626792845613278275866901579939874282843159993939030460099742057208632981365081688449474937942917260738131090185578716462234116075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P04AtanPositive.lo)) = N3.frac (-272376843801) 1099511627776 := root129_rup_cert (-272376843801 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P04AtanValue.lo = N3.frac (-272376843803) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P04AtanValue.hi = N3.frac (-272376843801) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-272376843803 : Int) * 1099511627776 = (-272376843803 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P04AtanPositive.hi)) = q11EdgeS005G018082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-272376843801 : Int) * 1099511627776 = (-272376843801 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P04AtanPositive.lo)) = q11EdgeS005G018082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P04 : EV := ⟨⟨((-1857706523 : Rat) / 1099511627776), ((-232213315 : Rat) / 137438953472)⟩, ⟨((59913561095 : Rat) / 2199023255552), ((59913561097 : Rat) / 2199023255552)⟩, ⟨((-272376843803 : Rat) / 1099511627776), ((-272376843801 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G018082P04AtU_exact : edge q11EdgeS005G018082P04U q11EdgeS005G018082Y = q11EdgeS005G018082P04 := by
  refine q11Edge082_exact q11EdgeS005G018082P04U q11EdgeS005G018082Y q11EdgeS005G018082P04LogArgument q11EdgeS005G018082P04AtanArgument q11EdgeS005G018082P04LogValue q11EdgeS005G018082P04AtanValue q11EdgeS005G018082P04
    q11EdgeS005G018082P04LogArgument_exact q11EdgeS005G018082P04AtanArgument_exact q11EdgeS005G018082P04LogValue_exact q11EdgeS005G018082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P04U = N3.frac (-4968859416915271348141) (19719906039674818205000) := by simp only [q11EdgeS005G018082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-4968859416915271348141 : Int) * 1 < (0 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P04LogValue.lo = N3.frac (59913561095) (1099511627776) := by simp only [q11EdgeS005G018082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P04LogValue.hi = N3.frac (59913561097) (1099511627776) := by simp only [q11EdgeS005G018082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (59913561095 : Int) * (2199023255552 : Int) = (59913561095 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) = N3.frac (59913561095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (59913561097 : Int) * (2199023255552 : Int) = (59913561097 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) = N3.frac (59913561097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P04AtanValue.lo = N3.frac (-272376843803) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P04AtanValue.hi = N3.frac (-272376843801) (1099511627776) := by simp only [q11EdgeS005G018082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((59913561097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2139109694455 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2139109694455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4968859416915271348141 : Int) * (-2139109694455 : Int) * (8672906395709053200918571384832000 : Int) = (2125787069821495110429062088451631 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) - (1 : Rat))) = N3.frac (2125787069821495110429062088451631) (8672906395709053200918571384832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-272376843803 : Int) * (33878540608238489066088169472 : Int) = (-8361096050977490618756015625 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.lo) = N3.frac (-8361096050977490618756015625) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8672906395709053200918571384832000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2125787069821495110429062088451631 : Int) * 33878540608238489066088169472 + (-8361096050977490618756015625 : Int) * 8672906395709053200918571384832000) * (8672906395709053200918571384832000 : Int) = (-14653519228742487972477911548369 : Int) * 8672906395709053200918571384832000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.lo)) = N3.frac (-14653519228742487972477911548369) (8672906395709053200918571384832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((59913561095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2139109694457 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2139109694457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4968859416915271348141 : Int) * (-2139109694457 : Int) * (43364531978545266004592856924160000 : Int) = (10628935349117413270979140984954437 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) - (1 : Rat))) = N3.frac (10628935349117413270979140984954437) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-272376843801 : Int) * (33878540608238489066088169472 : Int) = (-8361096050916097029387421875 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.hi) = N3.frac (-8361096050916097029387421875) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10628935349117413270979140984954437 : Int) * 33878540608238489066088169472 + (-8361096050916097029387421875 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (-73267596055190926636759015045563 : Int) * 43364531978545266004592856924160000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.hi)) = N3.frac (-73267596055190926636759015045563) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8672906395709053200918571384832000 : Nat) := by decide +kernel
  have hInt79 : (-1857706523 : Int) * 8672906395709053200918571384832000 ≤ (-14653519228742487972477911548369 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-14653519228742487972477911548369 : Int) * 1099511627776 < ((-1857706523 : Int)+1) * 8672906395709053200918571384832000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.lo))) = N3.frac (-1857706523) 1099511627776 := root129_rdn_cert (-1857706523 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((-1857706520 : Int)-1) * 43364531978545266004592856924160000 < (-73267596055190926636759015045563 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-73267596055190926636759015045563 : Int) * 1099511627776 ≤ (-1857706520 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.hi))) = N3.frac (-1857706520) 1099511627776 := root129_rup_cert (-1857706520 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P04.g.lo = N3.frac (-1857706523) (1099511627776) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1857706523 : Int) * 1099511627776 = (-1857706523 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.lo))) = q11EdgeS005G018082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P04.g.hi = N3.frac (-232213315) (137438953472) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1857706520 : Int) * 137438953472 = (-232213315 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P04AtanValue.hi))) = q11EdgeS005G018082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P04.l.lo = N3.frac (59913561095) (2199023255552) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (59913561095 : Int) * 2199023255552 = (59913561095 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.lo) = q11EdgeS005G018082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P04.l.hi = N3.frac (59913561097) (2199023255552) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (59913561097 : Int) * 2199023255552 = (59913561097 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P04LogValue.hi) = q11EdgeS005G018082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P04.a.lo = N3.frac (-272376843803) (1099511627776) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-272376843803 : Int) * 1099511627776 = (-272376843803 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P04AtanValue.lo = q11EdgeS005G018082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P04.a.hi = N3.frac (-272376843801) (1099511627776) := by simp only [q11EdgeS005G018082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-272376843801 : Int) * 1099511627776 = (-272376843801 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P04AtanValue.hi = q11EdgeS005G018082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P04_exact : edge (q11EdgeS005G018082X - pinnedEdge 4) q11EdgeS005G018082Y = q11EdgeS005G018082P04 := by
  rw [q11EdgeS005G018082P04U_exact]
  exact q11EdgeS005G018082P04AtU_exact

end Li2Lean.P0.Q11Data
end
