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

def q11EdgeS005G018082P02U : Rat := ((-38882906996566796891 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082P02LogArgument : Rat := ((385964808193750074407368113071157587647265881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082P02AtanArgument : Rat := ((-38882906996566796891 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082P02U_exact : q11EdgeS005G018082X - pinnedEdge 2 = q11EdgeS005G018082P02U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (16 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (-38882906996566796891 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 2) = N3.frac (-38882906996566796891) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P02U = N3.frac (-38882906996566796891) (19719906039674818205000) := by simp only [q11EdgeS005G018082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-38882906996566796891 : Int) * 19719906039674818205000 = (-38882906996566796891 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 2) = q11EdgeS005G018082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P02LogArgument_exact : q11EdgeS005G018082P02U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P02LogArgument := by
  have hBridge1 : q11EdgeS005G018082P02U = N3.frac (-38882906996566796891) (19719906039674818205000) := by simp only [q11EdgeS005G018082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38882906996566796891 : Int) * (-38882906996566796891 : Int) * (388874694213603372713468659599799422025000000 : Int) = (1511880456503663165613071157587647265881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02U * q11EdgeS005G018082P02U) = N3.frac (1511880456503663165613071157587647265881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02U ^ 2) = (q11EdgeS005G018082P02U * q11EdgeS005G018082P02U) := pow_two q11EdgeS005G018082P02U
  have hBridge8 : (q11EdgeS005G018082P02U ^ 2) = N3.frac (1511880456503663165613071157587647265881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1511880456503663165613071157587647265881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (385964808193750074407368113071157587647265881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P02U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P02LogArgument = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (385964808193750074407368113071157587647265881 : Int) * 388874694213603372713468659599799422025000000 = (385964808193750074407368113071157587647265881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P02U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P02AtanArgument_exact : q11EdgeS005G018082P02U / q11EdgeS005G018082Y = q11EdgeS005G018082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P02U = N3.frac (-38882906996566796891) (19719906039674818205000) := by simp only [q11EdgeS005G018082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38882906996566796891 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (-38882906996566796891 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02U / q11EdgeS005G018082Y) = N3.frac (-38882906996566796891) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P02AtanArgument = N3.frac (-38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-38882906996566796891 : Int) * 19645948597950000000000 = (-38882906996566796891 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P02U / q11EdgeS005G018082Y) = q11EdgeS005G018082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P02LogK : Int := 0
def q11EdgeS005G018082P02LogDown : Rat := ((136410520161 : Rat) / 137438953472)
def q11EdgeS005G018082P02LogUp : Rat := ((1091284161289 : Rat) / 1099511627776)
def q11EdgeS005G018082P02LogY : Rat := ((-1028433311 : Rat) / 273849473633)
theorem q11EdgeS005G018082P02LogK_exact : logRed q11EdgeS005G018082P02LogArgument = q11EdgeS005G018082P02LogK := by
  have hBridge1 : q11EdgeS005G018082P02LogArgument = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-11135151529453868728848106628715829677003479 : Int) * 385964808193750074407368113071157587647265881 + (11051829003594914500493729644833276895891731 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P02LogArgument.num = (385964808193750074407368113071157587647265881 : Int) ∧ q11EdgeS005G018082P02LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (-11135151529453868728848106628715829677003479) (11051829003594914500493729644833276895891731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 385964808193750074407368113071157587647265881 := by decide +kernel
  have hInt6 : (385964808193750074407368113071157587647265881 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 385964808193750074407368113071157587647265881 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (385964808193750074407368113071157587647265881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (385964808193750074407368113071157587647265881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P02LogArgument / pow2z (0 : Int)) = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (385964808193750074407368113071157587647265881 : Int) * 3 ≤ (4 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 388874694213603372713468659599799422025000000 ≤ (385964808193750074407368113071157587647265881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 385964808193750074407368113071157587647265881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P02LogDown_exact : rdn (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK) = q11EdgeS005G018082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogArgument = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (385964808193750074407368113071157587647265881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (385964808193750074407368113071157587647265881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK) = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : (1091284161288 : Int) * 388874694213603372713468659599799422025000000 ≤ (385964808193750074407368113071157587647265881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (385964808193750074407368113071157587647265881 : Int) * 1099511627776 < ((1091284161288 : Int)+1) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK)) = N3.frac (1091284161288) 1099511627776 := root129_rdn_cert (1091284161288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P02LogDown = N3.frac (136410520161) (137438953472) := by simp only [q11EdgeS005G018082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1091284161288 : Int) * 137438953472 = (136410520161 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK)) = q11EdgeS005G018082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P02LogUp_exact : rup (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK) = q11EdgeS005G018082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogArgument = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (385964808193750074407368113071157587647265881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (385964808193750074407368113071157587647265881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK) = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : ((1091284161289 : Int)-1) * 388874694213603372713468659599799422025000000 < (385964808193750074407368113071157587647265881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (385964808193750074407368113071157587647265881 : Int) * 1099511627776 ≤ (1091284161289 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK)) = N3.frac (1091284161289) 1099511627776 := root129_rup_cert (1091284161289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P02LogUp = N3.frac (1091284161289) (1099511627776) := by simp only [q11EdgeS005G018082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1091284161289 : Int) * 1099511627776 = (1091284161289 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P02LogArgument / pow2z q11EdgeS005G018082P02LogK)) = q11EdgeS005G018082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P02LogY_exact : logCoordinate q11EdgeS005G018082P02LogDown = q11EdgeS005G018082P02LogY := by
  have hBridge1 : q11EdgeS005G018082P02LogDown = N3.frac (136410520161) (137438953472) := by simp only [q11EdgeS005G018082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((136410520161 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-1028433311 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P02LogDown - (1 : Rat)) = N3.frac (-1028433311) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((136410520161 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (273849473633 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P02LogDown + (1 : Rat)) = N3.frac (273849473633) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-1028433311 : Int) * 137438953472 * (273849473633 : Int) = (-1028433311 : Int) * 137438953472 * (273849473633 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P02LogDown - (1 : Rat)) / (q11EdgeS005G018082P02LogDown + (1 : Rat))) = N3.frac (-1028433311) (273849473633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P02LogDown = ((q11EdgeS005G018082P02LogDown - (1 : Rat)) / (q11EdgeS005G018082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P02LogDown = N3.frac (-1028433311) (273849473633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1028433311 : Int) * 273849473633 = (-1028433311 : Int) * 273849473633 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P02LogDown = q11EdgeS005G018082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P02LogH0 : Rat := ((8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812 : Rat) / 8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785)
def q11EdgeS005G018082P02LogH1 : Rat := ((36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387 : Rat) / 109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065)
def q11EdgeS005G018082P02LogH2 : Rat := ((292286712623275113709821337718683262066101486816680481675970072647933792 : Rat) / 1461418840673451635055386639945135180218161427402375333760787859357104585)
def q11EdgeS005G018082P02LogH3 : Rat := ((556785094761000941202561006173935592625090078575 : Rat) / 3897452910004818781093292128230481923555188953653)
def q11EdgeS005G018082P02LogH4 : Rat := ((824938395375459354210068 : Rat) / 7424359886698045059650211)
def q11EdgeS005G018082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P02LogP1 : Rat := ((1057675075174422721 : Rat) / 74993534209071162218689)
def q11EdgeS005G018082P02LogP2 : Rat := ((1118676564645220754061181435601043841 : Rat) / 5624030173167126668244288785325370741060878721)
def q11EdgeS005G018082P02LogP3 : Rat := ((1183196319606998819767568433056964781080183412187511361 : Rat) / 421765899184257326134310718598884611895573283521609042932406308616769)
def q11EdgeS005G018082P02LogP4 : Rat := ((1251437256286432768765612809788805577748843716616356902741837368804033281 : Rat) / 31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841)
def q11EdgeS005G018082P02LogP5 : Rat := ((1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601 : Rat) / 2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449)
def q11EdgeS005G018082P02LogP6 : Rat := ((1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321 : Rat) / 177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361)
theorem q11EdgeS005G018082P02LogH6_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 6 0 = q11EdgeS005G018082P02LogH6 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P02LogH5_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 5 1 = q11EdgeS005G018082P02LogH5 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1057675075174422721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74993534209071162218689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH6)) = q11EdgeS005G018082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 5 0 q11EdgeS005G018082P02LogH6 q11EdgeS005G018082P02LogH5 q11EdgeS005G018082P02LogH6_exact hBridge32
theorem q11EdgeS005G018082P02LogH4_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 4 2 = q11EdgeS005G018082P02LogH4 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH4 = N3.frac (824938395375459354210068) (7424359886698045059650211) := by simp only [q11EdgeS005G018082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (824928876299782784405579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1057675075174422721 : Int) * (1 : Int) * (824928876299782784405579 : Int) = (1057675075174422721 : Int) * 74993534209071162218689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH5) = N3.frac (1057675075174422721) (824928876299782784405579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (824928876299782784405579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7424359886698045059650211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 824928876299782784405579 + (1057675075174422721 : Int) * 9) * (7424359886698045059650211 : Int) = (824938395375459354210068 : Int) * 9 * 824928876299782784405579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH5)) = N3.frac (824938395375459354210068) (7424359886698045059650211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7424359886698045059650211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7424359886698045059650211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (824938395375459354210068 : Int) * 7424359886698045059650211 = (824938395375459354210068 : Int) * 7424359886698045059650211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH5)) = q11EdgeS005G018082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 4 1 q11EdgeS005G018082P02LogH5 q11EdgeS005G018082P02LogH4 q11EdgeS005G018082P02LogH5_exact hBridge32
theorem q11EdgeS005G018082P02LogH3_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 3 3 = q11EdgeS005G018082P02LogH3 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH3 = N3.frac (556785094761000941202561006173935592625090078575) (3897452910004818781093292128230481923555188953653) := by simp only [q11EdgeS005G018082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P02LogH4 = N3.frac (824938395375459354210068) (7424359886698045059650211) := by simp only [q11EdgeS005G018082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7424359886698045059650211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (556778987143545540156184589747211703365026993379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1057675075174422721 : Int) * (824938395375459354210068 : Int) * (556778987143545540156184589747211703365026993379 : Int) = (872516779343006625202346674841322866155028 : Int) * 74993534209071162218689 * 7424359886698045059650211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH4) = N3.frac (872516779343006625202346674841322866155028) (556778987143545540156184589747211703365026993379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (556778987143545540156184589747211703365026993379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3897452910004818781093292128230481923555188953653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 556778987143545540156184589747211703365026993379 + (872516779343006625202346674841322866155028 : Int) * 7) * (3897452910004818781093292128230481923555188953653 : Int) = (556785094761000941202561006173935592625090078575 : Int) * 7 * 556778987143545540156184589747211703365026993379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH4)) = N3.frac (556785094761000941202561006173935592625090078575) (3897452910004818781093292128230481923555188953653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3897452910004818781093292128230481923555188953653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3897452910004818781093292128230481923555188953653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (556785094761000941202561006173935592625090078575 : Int) * 3897452910004818781093292128230481923555188953653 = (556785094761000941202561006173935592625090078575 : Int) * 3897452910004818781093292128230481923555188953653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH4)) = q11EdgeS005G018082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 3 2 q11EdgeS005G018082P02LogH4 q11EdgeS005G018082P02LogH3 q11EdgeS005G018082P02LogH4_exact hBridge32
theorem q11EdgeS005G018082P02LogH2_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 2 4 = q11EdgeS005G018082P02LogH2 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH2 = N3.frac (292286712623275113709821337718683262066101486816680481675970072647933792) (1461418840673451635055386639945135180218161427402375333760787859357104585) := by simp only [q11EdgeS005G018082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P02LogH3 = N3.frac (556785094761000941202561006173935592625090078575) (3897452910004818781093292128230481923555188953653) := by simp only [q11EdgeS005G018082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3897452910004818781093292128230481923555188953653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (292283768134690327011077327989027036043632285480475066752157571871420917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1057675075174422721 : Int) * (556785094761000941202561006173935592625090078575 : Int) * (292283768134690327011077327989027036043632285480475066752157571871420917 : Int) = (588897716957339748801945931245204493840267241082984762500155302575 : Int) * 74993534209071162218689 * 3897452910004818781093292128230481923555188953653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH3) = N3.frac (588897716957339748801945931245204493840267241082984762500155302575) (292283768134690327011077327989027036043632285480475066752157571871420917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (292283768134690327011077327989027036043632285480475066752157571871420917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1461418840673451635055386639945135180218161427402375333760787859357104585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 292283768134690327011077327989027036043632285480475066752157571871420917 + (588897716957339748801945931245204493840267241082984762500155302575 : Int) * 5) * (1461418840673451635055386639945135180218161427402375333760787859357104585 : Int) = (292286712623275113709821337718683262066101486816680481675970072647933792 : Int) * 5 * 292283768134690327011077327989027036043632285480475066752157571871420917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH3)) = N3.frac (292286712623275113709821337718683262066101486816680481675970072647933792) (1461418840673451635055386639945135180218161427402375333760787859357104585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1461418840673451635055386639945135180218161427402375333760787859357104585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1461418840673451635055386639945135180218161427402375333760787859357104585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (292286712623275113709821337718683262066101486816680481675970072647933792 : Int) * 1461418840673451635055386639945135180218161427402375333760787859357104585 = (292286712623275113709821337718683262066101486816680481675970072647933792 : Int) * 1461418840673451635055386639945135180218161427402375333760787859357104585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH3)) = q11EdgeS005G018082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 2 3 q11EdgeS005G018082P02LogH3 q11EdgeS005G018082P02LogH2 q11EdgeS005G018082P02LogH3_exact hBridge32
theorem q11EdgeS005G018082P02LogH1_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 1 5 = q11EdgeS005G018082P02LogH1 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH1 = N3.frac (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387) (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065) := by simp only [q11EdgeS005G018082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P02LogH2 = N3.frac (292286712623275113709821337718683262066101486816680481675970072647933792) (1461418840673451635055386639945135180218161427402375333760787859357104585) := by simp only [q11EdgeS005G018082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1461418840673451635055386639945135180218161427402375333760787859357104585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1057675075174422721 : Int) * (292286712623275113709821337718683262066101486816680481675970072647933792 : Int) * (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) = (309144370746307396366565504873060090255761212133169542900378810087172162434454687028488032 : Int) * 74993534209071162218689 * 1461418840673451635055386639945135180218161427402375333760787859357104585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH2) = N3.frac (309144370746307396366565504873060090255761212133169542900378810087172162434454687028488032) (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 + (309144370746307396366565504873060090255761212133169542900378810087172162434454687028488032 : Int) * 3) * (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) = (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387 : Int) * 3 * 109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH2)) = N3.frac (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387) (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387 : Int) * 109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 = (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387 : Int) * 109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH2)) = q11EdgeS005G018082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 1 4 q11EdgeS005G018082P02LogH2 q11EdgeS005G018082P02LogH1 q11EdgeS005G018082P02LogH2_exact hBridge32
theorem q11EdgeS005G018082P02LogH0_exact : hsum (q11EdgeS005G018082P02LogY ^ 2) 0 6 = q11EdgeS005G018082P02LogH0 := by
  have hBridge1 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge8 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P02LogH0 = N3.frac (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812) (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785) := by simp only [q11EdgeS005G018082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P02LogH1 = N3.frac (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387) (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065) := by simp only [q11EdgeS005G018082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1057675075174422721 : Int) * (36532630418312617506986150100750652081263353661759018779700816773539436503112019360161566684387 : Int) * (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) = (38639652624008199897997344305973464306236476557490762083015791560360097546449932125839860439630581014738728757027 : Int) * 74993534209071162218689 * 109596963821825613598769350605737337063519293701640656830473749184188047992848754716423614589065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH1) = N3.frac (38639652624008199897997344305973464306236476557490762083015791560360097546449932125839860439630581014738728757027) (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 + (38639652624008199897997344305973464306236476557490762083015791560360097546449932125839860439630581014738728757027 : Int) * 1) * (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) = (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812 : Int) * 1 * 8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH1)) = N3.frac (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812) (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812 : Int) * 8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 = (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812 : Int) * 8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P02LogY ^ 2) * q11EdgeS005G018082P02LogH1)) = q11EdgeS005G018082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 0 5 q11EdgeS005G018082P02LogH1 q11EdgeS005G018082P02LogH0 q11EdgeS005G018082P02LogH1_exact hBridge32
theorem q11EdgeS005G018082P02LogP0_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P02LogP0 := by
  have hBridge1 : q11EdgeS005G018082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P02LogP1_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P02LogP1 := by
  have hBridge1 : q11EdgeS005G018082P02LogP1 = N3.frac (1057675075174422721) (74993534209071162218689) := by simp only [q11EdgeS005G018082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge10 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1057675075174422721 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 1 * 74993534209071162218689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogP0 * (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1057675075174422721 : Int) * 74993534209071162218689 = (1057675075174422721 : Int) * 74993534209071162218689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P02LogP0 * (q11EdgeS005G018082P02LogY ^ 2)) = q11EdgeS005G018082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 0 q11EdgeS005G018082P02LogP0 q11EdgeS005G018082P02LogP1 q11EdgeS005G018082P02LogP0_exact hBridge19
theorem q11EdgeS005G018082P02LogP2_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P02LogP2 := by
  have hBridge1 : q11EdgeS005G018082P02LogP2 = N3.frac (1118676564645220754061181435601043841) (5624030173167126668244288785325370741060878721) := by simp only [q11EdgeS005G018082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P02LogP1 = N3.frac (1057675075174422721) (74993534209071162218689) := by simp only [q11EdgeS005G018082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge10 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge9.trans hBridge8
  have hInt11 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5624030173167126668244288785325370741060878721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1057675075174422721 : Int) * (1057675075174422721 : Int) * (5624030173167126668244288785325370741060878721 : Int) = (1118676564645220754061181435601043841 : Int) * 74993534209071162218689 * 74993534209071162218689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogP1 * (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (1118676564645220754061181435601043841) (5624030173167126668244288785325370741060878721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5624030173167126668244288785325370741060878721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5624030173167126668244288785325370741060878721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1118676564645220754061181435601043841 : Int) * 5624030173167126668244288785325370741060878721 = (1118676564645220754061181435601043841 : Int) * 5624030173167126668244288785325370741060878721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P02LogP1 * (q11EdgeS005G018082P02LogY ^ 2)) = q11EdgeS005G018082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 1 q11EdgeS005G018082P02LogP1 q11EdgeS005G018082P02LogP2 q11EdgeS005G018082P02LogP1_exact hBridge19
theorem q11EdgeS005G018082P02LogP3_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P02LogP3 := by
  have hBridge1 : q11EdgeS005G018082P02LogP3 = N3.frac (1183196319606998819767568433056964781080183412187511361) (421765899184257326134310718598884611895573283521609042932406308616769) := by simp only [q11EdgeS005G018082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P02LogP2 = N3.frac (1118676564645220754061181435601043841) (5624030173167126668244288785325370741060878721) := by simp only [q11EdgeS005G018082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge10 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge9.trans hBridge8
  have hInt11 : (5624030173167126668244288785325370741060878721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (421765899184257326134310718598884611895573283521609042932406308616769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1118676564645220754061181435601043841 : Int) * (1057675075174422721 : Int) * (421765899184257326134310718598884611895573283521609042932406308616769 : Int) = (1183196319606998819767568433056964781080183412187511361 : Int) * 5624030173167126668244288785325370741060878721 * 74993534209071162218689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogP2 * (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (1183196319606998819767568433056964781080183412187511361) (421765899184257326134310718598884611895573283521609042932406308616769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421765899184257326134310718598884611895573283521609042932406308616769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (421765899184257326134310718598884611895573283521609042932406308616769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1183196319606998819767568433056964781080183412187511361 : Int) * 421765899184257326134310718598884611895573283521609042932406308616769 = (1183196319606998819767568433056964781080183412187511361 : Int) * 421765899184257326134310718598884611895573283521609042932406308616769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P02LogP2 * (q11EdgeS005G018082P02LogY ^ 2)) = q11EdgeS005G018082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 2 q11EdgeS005G018082P02LogP2 q11EdgeS005G018082P02LogP3 q11EdgeS005G018082P02LogP2_exact hBridge19
theorem q11EdgeS005G018082P02LogP4_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P02LogP4 := by
  have hBridge1 : q11EdgeS005G018082P02LogP4 = N3.frac (1251437256286432768765612809788805577748843716616356902741837368804033281) (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841) := by simp only [q11EdgeS005G018082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P02LogP3 = N3.frac (1183196319606998819767568433056964781080183412187511361) (421765899184257326134310718598884611895573283521609042932406308616769) := by simp only [q11EdgeS005G018082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge10 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge9.trans hBridge8
  have hInt11 : (421765899184257326134310718598884611895573283521609042932406308616769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1183196319606998819767568433056964781080183412187511361 : Int) * (1057675075174422721 : Int) * (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 : Int) = (1251437256286432768765612809788805577748843716616356902741837368804033281 : Int) * 421765899184257326134310718598884611895573283521609042932406308616769 * 74993534209071162218689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogP3 * (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (1251437256286432768765612809788805577748843716616356902741837368804033281) (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1251437256286432768765612809788805577748843716616356902741837368804033281 : Int) * 31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 = (1251437256286432768765612809788805577748843716616356902741837368804033281 : Int) * 31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P02LogP3 * (q11EdgeS005G018082P02LogY ^ 2)) = q11EdgeS005G018082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 3 q11EdgeS005G018082P02LogP3 q11EdgeS005G018082P02LogP4 q11EdgeS005G018082P02LogP3_exact hBridge19
theorem q11EdgeS005G018082P02LogP5_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P02LogP5 := by
  have hBridge1 : q11EdgeS005G018082P02LogP5 = N3.frac (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601) (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449) := by simp only [q11EdgeS005G018082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P02LogP4 = N3.frac (1251437256286432768765612809788805577748843716616356902741837368804033281) (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841) := by simp only [q11EdgeS005G018082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge10 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge9.trans hBridge8
  have hInt11 : (31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1251437256286432768765612809788805577748843716616356902741837368804033281 : Int) * (1057675075174422721 : Int) * (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 : Int) = (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601 : Int) * 31629715388694260778865613450429245905777573939867433428708152722709393360129510740670595841 * 74993534209071162218689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogP4 * (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601) (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601 : Int) * 2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 = (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601 : Int) * 2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P02LogP4 * (q11EdgeS005G018082P02LogY ^ 2)) = q11EdgeS005G018082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 4 q11EdgeS005G018082P02LogP4 q11EdgeS005G018082P02LogP5 q11EdgeS005G018082P02LogP4_exact hBridge19
theorem q11EdgeS005G018082P02LogP6_exact : (q11EdgeS005G018082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P02LogP6 := by
  have hBridge1 : q11EdgeS005G018082P02LogP6 = N3.frac (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321) (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361) := by simp only [q11EdgeS005G018082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P02LogP5 = N3.frac (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601) (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449) := by simp only [q11EdgeS005G018082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge10 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge9.trans hBridge8
  have hInt11 : (2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1323613994118826091588881144925997671121745513346414408990218428770972195190451075646577601 : Int) * (1057675075174422721 : Int) * (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 : Int) = (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321 : Int) * 2372024143025227618285386456132241008822705267862543579366155727521026260773320577027801317579136800076749175872449 * 74993534209071162218689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P02LogP5 * (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321) (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321 : Int) * 177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 = (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321 : Int) * 177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P02LogP5 * (q11EdgeS005G018082P02LogY ^ 2)) = q11EdgeS005G018082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02LogY ^ 2) 5 q11EdgeS005G018082P02LogP5 q11EdgeS005G018082P02LogP6 q11EdgeS005G018082P02LogP5_exact hBridge19
def q11EdgeS005G018082P02LogPositive : QI := ⟨((-8258403311 : Rat) / 1099511627776), ((-8258403309 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P02LogPositive_exact : logPos q11EdgeS005G018082P02LogArgument q11EdgeS005G018082P02LogK = q11EdgeS005G018082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P02LogArgument q11EdgeS005G018082P02LogK q11EdgeS005G018082P02LogDown q11EdgeS005G018082P02LogUp q11EdgeS005G018082P02LogY q11EdgeS005G018082P02LogH0 q11EdgeS005G018082P02LogP6 q11EdgeS005G018082P02LogPositive
    q11EdgeS005G018082P02LogDown_exact q11EdgeS005G018082P02LogUp_exact q11EdgeS005G018082P02LogY_exact q11EdgeS005G018082P02LogH0_exact q11EdgeS005G018082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02LogDown = N3.frac (136410520161) (137438953472) := by simp only [q11EdgeS005G018082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P02LogUp = N3.frac (1091284161289) (1099511627776) := by simp only [q11EdgeS005G018082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P02LogY = N3.frac (-1028433311) (273849473633) := by simp only [q11EdgeS005G018082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P02LogH0 = N3.frac (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812) (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785) := by simp only [q11EdgeS005G018082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P02LogP6 = N3.frac (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321) (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361) := by simp only [q11EdgeS005G018082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (136410520161 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (273849473633 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-1028433311 : Int) * 1 < (0 : Int) * 273849473633 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G018082P02LogY) = N3.frac (1028433311) (273849473633) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1028433311) (273849473633))
  have hInt18 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-1028433311 : Int) * (8219102295235037705558762067842521069034979989620270993265812611651916353677102249333457405272148642846950633126792812 : Int) * (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) = (-8452798586936269350737640778492490569614904045543920930321618367306737515107189291167555142381504684847245905880133814456160532 : Int) * 273849473633 * 8219063655582413697358864070498215095570673753143713502503729595860355993579555799401331565411709012265935894398035785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0) = N3.frac (-8452798586936269350737640778492490569614904045543920930321618367306737515107189291167555142381504684847245905880133814456160532) (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8452798586936269350737640778492490569614904045543920930321618367306737515107189291167555142381504684847245905880133814456160532 : Int) * (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) = (-16905597173872538701475281556984981139229808091087841860643236734613475030214378582335110284763009369694491811760267628912321064 : Int) * 1 * 2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) = N3.frac (-16905597173872538701475281556984981139229808091087841860643236734613475030214378582335110284763009369694491811760267628912321064) (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48714117193202485856715842704578930205514382529118705750896692134485853577733580296617215461980854979295999822180998362527011276197121417316550348513 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1028433311 : Int) * (1399953530731547299741110378346418318897105377396300335717233367726400935101552636818786227462647974504072321 : Int) * (48714117193202485856715842704578930205514382529118705750896692134485853577733580296617215461980854979295999822180998362527011276197121417316550348513 : Int) = (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * 273849473633 * 177886473714705114642698272184554921209182379561147665559649332738456012855978452654472900635085424748240892019333970798945476738107999361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) = N3.frac (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831) (48714117193202485856715842704578930205514382529118705750896692134485853577733580296617215461980854979295999822180998362527011276197121417316550348513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (273849473633 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-1028433311 : Int) * (-1028433311 : Int) * (74993534209071162218689 : Int) = (1057675075174422721 : Int) * 273849473633 * 273849473633 := by decide +kernel
  have hBridge37 : (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) = N3.frac (1057675075174422721) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G018082P02LogY ^ 2) = (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogY) := pow_two q11EdgeS005G018082P02LogY
  have hBridge39 : (q11EdgeS005G018082P02LogY ^ 2) = N3.frac (1057675075174422721) (74993534209071162218689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 74993534209071162218689 - (1057675075174422721 : Int) * 1) * (74993534209071162218689 : Int) = (74992476533995987795968 : Int) * 1 * 74993534209071162218689 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2)) = N3.frac (74992476533995987795968) (74993534209071162218689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (48714117193202485856715842704578930205514382529118705750896692134485853577733580296617215461980854979295999822180998362527011276197121417316550348513 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (74993534209071162218689 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (48713430151204695281749479415709881317253640747525163251085590490312668633603424332363005891366930934381779314118399084595448636483203746901111341056 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (74992476533995987795968 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * 74993534209071162218689 * (48713430151204695281749479415709881317253640747525163251085590490312668633603424332363005891366930934381779314118399084595448636483203746901111341056 : Int) = (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * 48714117193202485856715842704578930205514382529118705750896692134485853577733580296617215461980854979295999822180998362527011276197121417316550348513 * (74992476533995987795968 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))) = N3.frac (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831) (48713430151204695281749479415709881317253640747525163251085590490312668633603424332363005891366930934381779314118399084595448636483203746901111341056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (48713430151204695281749479415709881317253640747525163251085590490312668633603424332363005891366930934381779314118399084595448636483203746901111341056 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * (24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 : Int) = (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * 1 * 48713430151204695281749479415709881317253640747525163251085590490312668633603424332363005891366930934381779314118399084595448636483203746901111341056 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2)))) = N3.frac (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831) (24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G018082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G018082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G018082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1091284161289 : Int) * 137438953472 - (136410520161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G018082P02LogUp - q11EdgeS005G018082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1091284161288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (136410520161 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1091284161288 : Int) = (1 : Int) * 1099511627776 * (136410520161 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P02LogUp - q11EdgeS005G018082P02LogDown) / q11EdgeS005G018082P02LogDown) = N3.frac (1) (1091284161288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-16905597173872538701475281556984981139229808091087841860643236734613475030214378582335110284763009369694491811760267628912321064 : Int) * 24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 - (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * 2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905) * (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) = (-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797 : Int) * 2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 * 24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) = N3.frac (-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797) (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G018082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797 : Int) * 1 + (0 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) * (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) = (-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogK : Rat) * L2.lo)) = N3.frac (-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797) (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-16905597173872538701475281556984981139229808091087841860643236734613475030214378582335110284763009369694491811760267628912321064 : Int) * 24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 + (1439758844856385441625859589219269696694403951591581713412085872130543055799985899524324826910610185246666680069484831 : Int) * 2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905) * (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) = (-211298766559137541295374584021404919651709658102445141087383940184306023533746153142122405401492492526313785807404317054270198870156065164795168465187 : Int) * 2250786255837364793073374288012732007988043797049574521663601177445722304613758083176007185707304421943988885297023173111347956905 * 24356715075602347640874739707854940658626820373762581625542795245156334316801712166181502945683465467190889657059199542297724318241601873450555670528 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) = N3.frac (-211298766559137541295374584021404919651709658102445141087383940184306023533746153142122405401492492526313785807404317054270198870156065164795168465187) (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1091284161288 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-211298766559137541295374584021404919651709658102445141087383940184306023533746153142122405401492492526313785807404317054270198870156065164795168465187 : Int) * 1091284161288 + (1 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) * (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) = (-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 * 1091284161288 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogUp - q11EdgeS005G018082P02LogDown) / q11EdgeS005G018082P02LogDown)) = N3.frac (-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507) (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G018082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507 : Int) * 1 + (0 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) * (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Int) = (-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogUp - q11EdgeS005G018082P02LogDown) / q11EdgeS005G018082P02LogDown)) + ((q11EdgeS005G018082P02LogK : Rat) * L2.hi)) = N3.frac (-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507) (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Nat) := by decide +kernel
  have hInt114 : (-8258403311 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 ≤ (-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-211298766559137541295374584024730762583327908472600876738480453183670096661922706900104323766114046985211753235305507404433708398075865195755678424797 : Int) * 1099511627776 < ((-8258403311 : Int)+1) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogK : Rat) * L2.lo))) = N3.frac (-8258403311) 1099511627776 := root129_rdn_cert (-8258403311 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 : Nat) := by decide +kernel
  have hInt118 : ((-8258403309 : Int)-1) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 < (-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-211298766533358732337753861671879719930691074619988984107801049887612662011835566173018829724434896061050129485896005037901639471043035721106122121507 : Int) * 1099511627776 ≤ (-8258403309 : Int) * 28132005912320711525210324362572456460713977531695781777501928508155566135905977551939635902264402614605477553903375471353871587569050163835391799459840 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogUp - q11EdgeS005G018082P02LogDown) / q11EdgeS005G018082P02LogDown)) + ((q11EdgeS005G018082P02LogK : Rat) * L2.hi))) = N3.frac (-8258403309) 1099511627776 := root129_rup_cert (-8258403309 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G018082P02LogPositive.lo = N3.frac (-8258403311) (1099511627776) := by simp only [q11EdgeS005G018082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G018082P02LogPositive.hi = N3.frac (-8258403309) (1099511627776) := by simp only [q11EdgeS005G018082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-8258403311 : Int) * 1099511627776 = (-8258403311 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogK : Rat) * L2.lo))) = q11EdgeS005G018082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-8258403309 : Int) * 1099511627776 = (-8258403309 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G018082P02LogY * q11EdgeS005G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P02LogY) * q11EdgeS005G018082P02LogP6) / ((1 : Rat) - (q11EdgeS005G018082P02LogY ^ 2))))) + ((q11EdgeS005G018082P02LogUp - q11EdgeS005G018082P02LogDown) / q11EdgeS005G018082P02LogDown)) + ((q11EdgeS005G018082P02LogK : Rat) * L2.hi))) = q11EdgeS005G018082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G018082P02LogValue : QI := ⟨((-8258403311 : Rat) / 1099511627776), ((-8258403309 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P02LogValue_exact : logI q11EdgeS005G018082P02LogArgument = q11EdgeS005G018082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P02LogArgument q11EdgeS005G018082P02LogK q11EdgeS005G018082P02LogPositive q11EdgeS005G018082P02LogValue q11EdgeS005G018082P02LogK_exact q11EdgeS005G018082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02LogArgument = N3.frac (385964808193750074407368113071157587647265881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (385964808193750074407368113071157587647265881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P02LogPositive.lo = N3.frac (-8258403311) (1099511627776) := by simp only [q11EdgeS005G018082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P02LogPositive.hi = N3.frac (-8258403309) (1099511627776) := by simp only [q11EdgeS005G018082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P02LogValue.lo = N3.frac (-8258403311) (1099511627776) := by simp only [q11EdgeS005G018082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P02LogValue.hi = N3.frac (-8258403309) (1099511627776) := by simp only [q11EdgeS005G018082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-8258403311 : Int) * 1099511627776 = (-8258403311 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P02LogPositive.lo = q11EdgeS005G018082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-8258403309 : Int) * 1099511627776 = (-8258403309 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P02LogPositive.hi = q11EdgeS005G018082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P02AtanMagnitude : Rat := ((38882906996566796891 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P02AtanReduced : Rat := ((38882906996566796891 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P02AtanRatio : Rat := ((38882906996566796891 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082P02AtanDown : Rat := ((2176133575 : Rat) / 1099511627776)
def q11EdgeS005G018082P02AtanUp : Rat := ((272016697 : Rat) / 137438953472)
def q11EdgeS005G018082P02AtanIndex : Nat := 0
theorem q11EdgeS005G018082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P02AtanArgument = q11EdgeS005G018082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P02AtanArgument = N3.frac (-38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-38882906996566796891 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P02AtanArgument) = N3.frac (38882906996566796891) (19645948597950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-38882906996566796891) (19645948597950000000000))
  have hBridge8 : q11EdgeS005G018082P02AtanMagnitude = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38882906996566796891 : Int) * 19645948597950000000000 = (38882906996566796891 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P02AtanArgument) = q11EdgeS005G018082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P02AtanMagnitude = q11EdgeS005G018082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P02AtanMagnitude = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (38882906996566796891 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P02AtanReduced = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38882906996566796891 : Int) * 19645948597950000000000 = (38882906996566796891 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P02AtanMagnitude = q11EdgeS005G018082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P02AtanIndex_exact : atIdx q11EdgeS005G018082P02AtanReduced = q11EdgeS005G018082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P02AtanReduced = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (38882906996566796891 : Int) * 8 < (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G018082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G018082P02AtanIndex]
theorem q11EdgeS005G018082P02AtanRatio_exact : (q11EdgeS005G018082P02AtanReduced - (q11EdgeS005G018082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P02AtanReduced * ((q11EdgeS005G018082P02AtanIndex : Rat) / 4)) = q11EdgeS005G018082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P02AtanReduced = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G018082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G018082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((38882906996566796891 : Int) * 1 - (0 : Int) * 19645948597950000000000) * (19645948597950000000000 : Int) = (38882906996566796891 : Int) * 19645948597950000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P02AtanReduced - ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (38882906996566796891) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38882906996566796891 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19645948597950000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P02AtanReduced * ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P02AtanReduced * ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (38882906996566796891 : Int) * 1 * (19645948597950000000000 : Int) = (38882906996566796891 : Int) * 19645948597950000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P02AtanReduced - ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P02AtanReduced * ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38882906996566796891) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P02AtanRatio = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (38882906996566796891 : Int) * 19645948597950000000000 = (38882906996566796891 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P02AtanReduced - ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P02AtanReduced * ((q11EdgeS005G018082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P02AtanDown_exact : rdn q11EdgeS005G018082P02AtanRatio = q11EdgeS005G018082P02AtanDown := by
  have hBridge1 : q11EdgeS005G018082P02AtanRatio = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19645948597950000000000 : Nat) := by decide +kernel
  have hInt3 : (2176133575 : Int) * 19645948597950000000000 ≤ (38882906996566796891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38882906996566796891 : Int) * 1099511627776 < ((2176133575 : Int)+1) * 19645948597950000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P02AtanRatio) = N3.frac (2176133575) 1099511627776 := root129_rdn_cert (2176133575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2176133575 : Int) * 1099511627776 = (2176133575 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P02AtanRatio) = q11EdgeS005G018082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P02AtanUp_exact : rup q11EdgeS005G018082P02AtanRatio = q11EdgeS005G018082P02AtanUp := by
  have hBridge1 : q11EdgeS005G018082P02AtanRatio = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19645948597950000000000 : Nat) := by decide +kernel
  have hInt3 : ((2176133576 : Int)-1) * 19645948597950000000000 < (38882906996566796891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38882906996566796891 : Int) * 1099511627776 ≤ (2176133576 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P02AtanRatio) = N3.frac (2176133576) 1099511627776 := root129_rup_cert (2176133576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P02AtanUp = N3.frac (272016697) (137438953472) := by simp only [q11EdgeS005G018082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2176133576 : Int) * 137438953472 = (272016697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P02AtanRatio) = q11EdgeS005G018082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P02AtanH0 : Rat := ((23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509 : Rat) / (9 * 2 ^ 400))
def q11EdgeS005G018082P02AtanH1 : Rat := ((6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603 : Rat) / (9 * 2 ^ 320))
def q11EdgeS005G018082P02AtanH2 : Rat := ((15901579090838722858528868391613662587089031477863289491495428110678693609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS005G018082P02AtanH3 : Rat := ((13153474661543824895807491134350971106332965734909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G018082P02AtanH4 : Rat := ((1208921945067717703749301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G018082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P02AtanP1 : Rat := ((4735557336242280625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P02AtanP2 : Rat := ((22425503284838084478237529901250390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P02AtanP3 : Rat := ((106197256599440353474895591205575830540015507922119140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P02AtanP4 : Rat := ((502903197578283717094672692257740334065094695802486457821797851715087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P02AtanP5 : Rat := ((2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P02AtanP6 : Rat := ((11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P02AtanH6_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 6 0 = q11EdgeS005G018082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P02AtanH5_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 5 1 = q11EdgeS005G018082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4735557336242280625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH6)) = q11EdgeS005G018082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P02AtanDown ^ 2) 5 0 q11EdgeS005G018082P02AtanH6 q11EdgeS005G018082P02AtanH5 q11EdgeS005G018082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7c8308d44d31e20 : q11EdgeS005G018082P02AtanH4 = N3.frac (1208921945067717703749301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanH4_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 4 2 = q11EdgeS005G018082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH4 = N3.frac (1208921945067717703749301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7c8308d44d31e20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4735557336242280625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-430505212385661875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH5) = N3.frac (-430505212385661875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-430505212385661875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208921945067717703749301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH5)) = N3.frac (1208921945067717703749301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208921945067717703749301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208921945067717703749301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH5)) = q11EdgeS005G018082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P02AtanDown ^ 2) 4 1 q11EdgeS005G018082P02AtanH5 q11EdgeS005G018082P02AtanH4 q11EdgeS005G018082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_66edb4c004fedd96 : q11EdgeS005G018082P02AtanH3 = N3.frac (13153474661543824895807491134350971106332965734909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanH3_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 3 3 = q11EdgeS005G018082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH3 = N3.frac (13153474661543824895807491134350971106332965734909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66edb4c004fedd96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P02AtanH4 = N3.frac (1208921945067717703749301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7c8308d44d31e20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4735557336242280625 : Int) * (1208921945067717703749301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-5724919185909717953194299368010081489593125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH4) = N3.frac (-5724919185909717953194299368010081489593125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-5724919185909717953194299368010081489593125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153474661543824895807491134350971106332965734909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH4)) = N3.frac (13153474661543824895807491134350971106332965734909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153474661543824895807491134350971106332965734909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153474661543824895807491134350971106332965734909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH4)) = q11EdgeS005G018082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P02AtanDown ^ 2) 3 2 q11EdgeS005G018082P02AtanH4 q11EdgeS005G018082P02AtanH3 q11EdgeS005G018082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c92564da8845cf9 : q11EdgeS005G018082P02AtanH2 = N3.frac (15901579090838722858528868391613662587089031477863289491495428110678693609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanH2_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 2 4 = q11EdgeS005G018082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH2 = N3.frac (15901579090838722858528868391613662587089031477863289491495428110678693609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c92564da8845cf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P02AtanH3 = N3.frac (13153474661543824895807491134350971106332965734909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_66edb4c004fedd96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4735557336242280625 : Int) * (13153474661543824895807491134350971106332965734909 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-8898433347221544161823014520811071664718803456226319805540190976875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH3) = N3.frac (-8898433347221544161823014520811071664718803456226319805540190976875) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-8898433347221544161823014520811071664718803456226319805540190976875 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15901579090838722858528868391613662587089031477863289491495428110678693609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH3)) = N3.frac (15901579090838722858528868391613662587089031477863289491495428110678693609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15901579090838722858528868391613662587089031477863289491495428110678693609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15901579090838722858528868391613662587089031477863289491495428110678693609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH3)) = q11EdgeS005G018082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P02AtanDown ^ 2) 2 3 q11EdgeS005G018082P02AtanH3 q11EdgeS005G018082P02AtanH2 q11EdgeS005G018082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97c16dde30ea73d6 : q11EdgeS005G018082P02AtanH1 = N3.frac (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603) (((9 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanH1_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 1 5 = q11EdgeS005G018082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH1 = N3.frac (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97c16dde30ea73d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P02AtanH2 = N3.frac (15901579090838722858528868391613662587089031477863289491495428110678693609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c92564da8845cf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4735557336242280625 : Int) * (15901579090838722858528868391613662587089031477863289491495428110678693609 : Int) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (-15060567904291633789238522085610152311316220966053893926728855128508110393258813737154405125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH2) = N3.frac (-15060567904291633789238522085610152311316220966053893926728855128508110393258813737154405125) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 320 : Nat) : Int) + (-15060567904291633789238522085610152311316220966053893926728855128508110393258813737154405125 : Int) * 3) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603 : Int) * 3 * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH2)) = N3.frac (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603 : Int) * ((9 * 2 ^ 320 : Nat) : Int) = (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603 : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH2)) = q11EdgeS005G018082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P02AtanDown ^ 2) 1 4 q11EdgeS005G018082P02AtanH2 q11EdgeS005G018082P02AtanH1 q11EdgeS005G018082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad517152853ca7a6 : q11EdgeS005G018082P02AtanH0 = N3.frac (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509) (((9 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanH0_exact : hsum (-q11EdgeS005G018082P02AtanDown ^ 2) 0 6 = q11EdgeS005G018082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge8 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (-4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P02AtanH0 = N3.frac (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad517152853ca7a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P02AtanH1 = N3.frac (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97c16dde30ea73d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4735557336242280625 : Int) * (6407946047194825955551275879986570733655802250848992255947198094611530669231528391255149106404603 : Int) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (-30345195914038181448334696346907445958997207796930093810070044189973903252229644538448682566946704380785506717716875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH1) = N3.frac (-30345195914038181448334696346907445958997207796930093810070044189973903252229644538448682566946704380785506717716875) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 400 : Nat) : Int) + (-30345195914038181448334696346907445958997207796930093810070044189973903252229644538448682566946704380785506717716875 : Int) * 1) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509 : Int) * 1 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH1)) = N3.frac (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509 : Int) * ((9 * 2 ^ 400 : Nat) : Int) = (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509 : Int) * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P02AtanDown ^ 2)) * q11EdgeS005G018082P02AtanH1)) = q11EdgeS005G018082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P02AtanDown ^ 2) 0 5 q11EdgeS005G018082P02AtanH1 q11EdgeS005G018082P02AtanH0 q11EdgeS005G018082P02AtanH1_exact hBridge33
theorem q11EdgeS005G018082P02AtanP0_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_28ae03f3ff5ee9d6 : q11EdgeS005G018082P02AtanP1 = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanP1_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP1 = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28ae03f3ff5ee9d6
  have hBridge2 : q11EdgeS005G018082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge10 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4735557336242280625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P02AtanP0 * (q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4735557336242280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4735557336242280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P02AtanP0 * (q11EdgeS005G018082P02AtanDown ^ 2)) = q11EdgeS005G018082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02AtanDown ^ 2) 0 q11EdgeS005G018082P02AtanP0 q11EdgeS005G018082P02AtanP1 q11EdgeS005G018082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3df597986d038072 : q11EdgeS005G018082P02AtanP2 = N3.frac (22425503284838084478237529901250390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanP2_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP2 = N3.frac (22425503284838084478237529901250390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3df597986d038072
  have hBridge2 : q11EdgeS005G018082P02AtanP1 = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28ae03f3ff5ee9d6
  have hBridge3 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge10 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4735557336242280625 : Int) * (4735557336242280625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22425503284838084478237529901250390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P02AtanP1 * (q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (22425503284838084478237529901250390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22425503284838084478237529901250390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22425503284838084478237529901250390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P02AtanP1 * (q11EdgeS005G018082P02AtanDown ^ 2)) = q11EdgeS005G018082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02AtanDown ^ 2) 1 q11EdgeS005G018082P02AtanP1 q11EdgeS005G018082P02AtanP2 q11EdgeS005G018082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83cafec32737f052 : q11EdgeS005G018082P02AtanP3 = N3.frac (106197256599440353474895591205575830540015507922119140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanP3_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP3 = N3.frac (106197256599440353474895591205575830540015507922119140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83cafec32737f052
  have hBridge2 : q11EdgeS005G018082P02AtanP2 = N3.frac (22425503284838084478237529901250390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3df597986d038072
  have hBridge3 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge10 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22425503284838084478237529901250390625 : Int) * (4735557336242280625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106197256599440353474895591205575830540015507922119140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P02AtanP2 * (q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (106197256599440353474895591205575830540015507922119140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106197256599440353474895591205575830540015507922119140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106197256599440353474895591205575830540015507922119140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P02AtanP2 * (q11EdgeS005G018082P02AtanDown ^ 2)) = q11EdgeS005G018082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02AtanDown ^ 2) 2 q11EdgeS005G018082P02AtanP2 q11EdgeS005G018082P02AtanP3 q11EdgeS005G018082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e86aeed8bc5a1156 : q11EdgeS005G018082P02AtanP4 = N3.frac (502903197578283717094672692257740334065094695802486457821797851715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanP4_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP4 = N3.frac (502903197578283717094672692257740334065094695802486457821797851715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e86aeed8bc5a1156
  have hBridge2 : q11EdgeS005G018082P02AtanP3 = N3.frac (106197256599440353474895591205575830540015507922119140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83cafec32737f052
  have hBridge3 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge10 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106197256599440353474895591205575830540015507922119140625 : Int) * (4735557336242280625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (502903197578283717094672692257740334065094695802486457821797851715087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P02AtanP3 * (q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (502903197578283717094672692257740334065094695802486457821797851715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (502903197578283717094672692257740334065094695802486457821797851715087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (502903197578283717094672692257740334065094695802486457821797851715087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P02AtanP3 * (q11EdgeS005G018082P02AtanDown ^ 2)) = q11EdgeS005G018082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02AtanDown ^ 2) 3 q11EdgeS005G018082P02AtanP3 q11EdgeS005G018082P02AtanP4 q11EdgeS005G018082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1517f35d2fdac5af : q11EdgeS005G018082P02AtanP5 = N3.frac (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanP5_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP5 = N3.frac (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1517f35d2fdac5af
  have hBridge2 : q11EdgeS005G018082P02AtanP4 = N3.frac (502903197578283717094672692257740334065094695802486457821797851715087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e86aeed8bc5a1156
  have hBridge3 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge10 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (502903197578283717094672692257740334065094695802486457821797851715087890625 : Int) * (4735557336242280625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P02AtanP4 * (q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P02AtanP4 * (q11EdgeS005G018082P02AtanDown ^ 2)) = q11EdgeS005G018082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02AtanDown ^ 2) 4 q11EdgeS005G018082P02AtanP4 q11EdgeS005G018082P02AtanP5 q11EdgeS005G018082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_623f4042f3c1b398 : q11EdgeS005G018082P02AtanP6 = N3.frac (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanP6_exact : (q11EdgeS005G018082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P02AtanP6 = N3.frac (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_623f4042f3c1b398
  have hBridge2 : q11EdgeS005G018082P02AtanP5 = N3.frac (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1517f35d2fdac5af
  have hBridge3 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2176133575 : Int) * (2176133575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4735557336242280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P02AtanDown ^ 2) = (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanDown) := pow_two q11EdgeS005G018082P02AtanDown
  have hBridge10 : (q11EdgeS005G018082P02AtanDown ^ 2) = N3.frac (4735557336242280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2381526926711542591800790939745033125815687877467153085961880692953525964471173191070556640625 : Int) * (4735557336242280625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P02AtanP5 * (q11EdgeS005G018082P02AtanDown ^ 2)) = N3.frac (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P02AtanP5 * (q11EdgeS005G018082P02AtanDown ^ 2)) = q11EdgeS005G018082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P02AtanDown ^ 2) 5 q11EdgeS005G018082P02AtanP5 q11EdgeS005G018082P02AtanP6 q11EdgeS005G018082P02AtanP5_exact hBridge19
def q11EdgeS005G018082P02AtanSeries : QI := ⟨((794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Rat) / (117 * 2 ^ 520)), ((794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS005G018082P02AtanShifted : QI := ⟨((794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Rat) / (117 * 2 ^ 520)), ((794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS005G018082P02AtanPositive : QI := ⟨((794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Rat) / (117 * 2 ^ 520)), ((794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS005G018082P02AtanValue : QI := ⟨((-2176130735 : Rat) / 1099511627776), ((-2176130733 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_965b21912610d925 : q11EdgeS005G018082P02AtanSeries.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e357de0925e27ecc : q11EdgeS005G018082P02AtanSeries.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanSeries_exact : atser q11EdgeS005G018082P02AtanRatio = q11EdgeS005G018082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P02AtanRatio q11EdgeS005G018082P02AtanDown q11EdgeS005G018082P02AtanUp q11EdgeS005G018082P02AtanH0 q11EdgeS005G018082P02AtanP6 q11EdgeS005G018082P02AtanSeries
    q11EdgeS005G018082P02AtanDown_exact q11EdgeS005G018082P02AtanUp_exact q11EdgeS005G018082P02AtanH0_exact q11EdgeS005G018082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02AtanDown = N3.frac (2176133575) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P02AtanUp = N3.frac (272016697) (137438953472) := by simp only [q11EdgeS005G018082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P02AtanH0 = N3.frac (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad517152853ca7a6
  have hBridge7 : q11EdgeS005G018082P02AtanP6 = N3.frac (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_623f4042f3c1b398
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2176133575 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (2176133575 : Int) * (23240218557586263268721824213330759961521393138255214685382124138821638624248318522022269730838673536218747762248009723509 : Int) * (((9 * 2 ^ 440 : Nat) : Int) : Int) = (50573819893501538457854809005877029332532411688931789595693102043307728746743575073067038058984250390629595549884011436254401714675 : Int) * 1099511627776 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanH0) = N3.frac (50573819893501538457854809005877029332532411688931789595693102043307728746743575073067038058984250390629595549884011436254401714675) (((9 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2176133575 : Int) * (11277857309247377708736690719167541092895255678394174389019487998510356568582152932126507828331053256988525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) = N3.frac (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) / (13 : Rat)) = N3.frac (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : ((50573819893501538457854809005877029332532411688931789595693102043307728746743575073067038058984250390629595549884011436254401714675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanH0) - ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) / (13 : Rat))) = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt37 : ((50573819893501538457854809005877029332532411688931789595693102043307728746743575073067038058984250390629595549884011436254401714675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (24542123944712376612688483508371382222441559839962964972350419162867936914113413141385189832731541207645833492279052734375 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (794819956655321809430448858520260653779571986051431994510612573526087434055220697170732137011020097117177768400148362450461243247145438949148905589734935775 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanH0) + ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) / (13 : Rat))) = N3.frac (794819956655321809430448858520260653779571986051431994510612573526087434055220697170732137011020097117177768400148362450461243247145438949148905589734935775) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((272016697 : Int) * 1099511627776 - (2176133575 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082P02AtanUp - q11EdgeS005G018082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt47 : ((794819956655321809430448858520260653779571986051431994510612573526087434055220697170732137011020097117177768400148362450461243247145438949148905589734935775 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 520 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanH0) + ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P02AtanUp - q11EdgeS005G018082P02AtanDown)) = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082P02AtanSeries.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_965b21912610d925
  have hBridge52 : q11EdgeS005G018082P02AtanSeries.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e357de0925e27ecc
  have hInt53 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt54 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanH0) - ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) / (13 : Rat))) = q11EdgeS005G018082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt58 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanH0) + ((q11EdgeS005G018082P02AtanDown * q11EdgeS005G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P02AtanUp - q11EdgeS005G018082P02AtanDown)) = q11EdgeS005G018082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_546c6e951bcc8ada : q11EdgeS005G018082P02AtanShifted.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2456eb761fa29fcc : q11EdgeS005G018082P02AtanShifted.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanShifted_exact : atanS q11EdgeS005G018082P02AtanReduced = q11EdgeS005G018082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P02AtanReduced q11EdgeS005G018082P02AtanRatio q11EdgeS005G018082P02AtanIndex q11EdgeS005G018082P02AtanSeries q11EdgeS005G018082P02AtanShifted
    q11EdgeS005G018082P02AtanIndex_exact q11EdgeS005G018082P02AtanRatio_exact q11EdgeS005G018082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02AtanSeries.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_965b21912610d925
  have hBridge5 : q11EdgeS005G018082P02AtanSeries.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e357de0925e27ecc
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt8 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt9 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G018082P02AtanSeries.lo) = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt13 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt14 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G018082P02AtanSeries.hi) = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G018082P02AtanShifted.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_546c6e951bcc8ada
  have hBridge17 : q11EdgeS005G018082P02AtanShifted.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2456eb761fa29fcc
  have hInt18 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt19 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt20 : (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G018082P02AtanSeries.lo) = q11EdgeS005G018082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt23 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt24 : (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G018082P02AtanSeries.hi) = q11EdgeS005G018082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G018082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cb5a4d92a1f001b : q11EdgeS005G018082P02AtanPositive.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df53d604e17eacde : q11EdgeS005G018082P02AtanPositive.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P02AtanPositive_exact : atanP q11EdgeS005G018082P02AtanMagnitude = q11EdgeS005G018082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P02AtanMagnitude q11EdgeS005G018082P02AtanReduced q11EdgeS005G018082P02AtanShifted q11EdgeS005G018082P02AtanPositive
    q11EdgeS005G018082P02AtanReduced_exact q11EdgeS005G018082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02AtanMagnitude = N3.frac (38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (38882906996566796891 : Int) * 1 ≤ (1 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P02AtanShifted.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_546c6e951bcc8ada
  have hBridge10 : q11EdgeS005G018082P02AtanShifted.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2456eb761fa29fcc
  have hBridge11 : q11EdgeS005G018082P02AtanPositive.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cb5a4d92a1f001b
  have hBridge12 : q11EdgeS005G018082P02AtanPositive.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df53d604e17eacde
  have hInt13 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt14 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt15 : (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P02AtanShifted.lo = q11EdgeS005G018082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt18 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt19 : (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P02AtanShifted.hi = q11EdgeS005G018082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P02AtanValue_exact : atanI q11EdgeS005G018082P02AtanArgument = q11EdgeS005G018082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P02AtanArgument q11EdgeS005G018082P02AtanMagnitude q11EdgeS005G018082P02AtanPositive q11EdgeS005G018082P02AtanValue
    q11EdgeS005G018082P02AtanMagnitude_exact q11EdgeS005G018082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02AtanArgument = N3.frac (-38882906996566796891) (19645948597950000000000) := by simp only [q11EdgeS005G018082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-38882906996566796891 : Int) * 1 < (0 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P02AtanPositive.lo = N3.frac (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cb5a4d92a1f001b
  have hBridge10 : q11EdgeS005G018082P02AtanPositive.hi = N3.frac (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df53d604e17eacde
  have hBridge11 : (-q11EdgeS005G018082P02AtanPositive.hi) = N3.frac (-794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367) (((117 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((117 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt13 : (-2176130735 : Int) * ((117 * 2 ^ 520 : Nat) : Int) ≤ (-794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166795468653482541193347538623907565274802988945177112159395606479181750480105716423634397522919916618658133037607938428442141011281842724168732567075005923328 rfl
  have hInt14 : (-794819957020566389817419949591907529665372443824017977202414198176608798331389190612644714565095911175606329025848113391665818125912852103625634970570886367 : Int) * 1099511627776 < ((-2176130735 : Int)+1) * ((117 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234795194464158127133093658122353937935458976113206254290180505883172525748657162625535341455775174847513701178793691766729495286701580938866848087955224920063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P02AtanPositive.hi)) = N3.frac (-2176130735) 1099511627776 := root129_rdn_cert (-2176130735 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P02AtanPositive.lo) = N3.frac (-794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025) (((117 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((117 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt18 : ((-2176130733 : Int)-1) * ((117 * 2 ^ 520 : Nat) : Int) < (-794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166795468653482541193348024342219220833728864857193874329691828851365330543519817900678113457834229821567570310762617726038818457323442724168732567075005923327 rfl
  have hInt19 : (-794819956655321809430448858520260212021340981228652966117909422841207430107143577837362634703475165494313314358711817517044254079403701324146044566785717025 : Int) * 1099511627776 ≤ (-2176130733 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234795194464158127133093172404042282376533100201189492119884283510988945685243061148491625520860861644604263905639012469132817840659980938866848087955224920064 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P02AtanPositive.lo)) = N3.frac (-2176130733) 1099511627776 := root129_rup_cert (-2176130733 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P02AtanValue.lo = N3.frac (-2176130735) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P02AtanValue.hi = N3.frac (-2176130733) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-2176130735 : Int) * 1099511627776 = (-2176130735 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P02AtanPositive.hi)) = q11EdgeS005G018082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-2176130733 : Int) * 1099511627776 = (-2176130733 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P02AtanPositive.lo)) = q11EdgeS005G018082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P02 : EV := ⟨⟨((8144621 : Rat) / 1099511627776), ((509039 : Rat) / 68719476736)⟩, ⟨((-8258403311 : Rat) / 2199023255552), ((-8258403309 : Rat) / 2199023255552)⟩, ⟨((-2176130735 : Rat) / 1099511627776), ((-2176130733 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G018082P02AtU_exact : edge q11EdgeS005G018082P02U q11EdgeS005G018082Y = q11EdgeS005G018082P02 := by
  refine q11Edge082_exact q11EdgeS005G018082P02U q11EdgeS005G018082Y q11EdgeS005G018082P02LogArgument q11EdgeS005G018082P02AtanArgument q11EdgeS005G018082P02LogValue q11EdgeS005G018082P02AtanValue q11EdgeS005G018082P02
    q11EdgeS005G018082P02LogArgument_exact q11EdgeS005G018082P02AtanArgument_exact q11EdgeS005G018082P02LogValue_exact q11EdgeS005G018082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P02U = N3.frac (-38882906996566796891) (19719906039674818205000) := by simp only [q11EdgeS005G018082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-38882906996566796891 : Int) * 1 < (0 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P02LogValue.lo = N3.frac (-8258403311) (1099511627776) := by simp only [q11EdgeS005G018082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P02LogValue.hi = N3.frac (-8258403309) (1099511627776) := by simp only [q11EdgeS005G018082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-8258403311 : Int) * (2199023255552 : Int) = (-8258403311 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) = N3.frac (-8258403311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-8258403309 : Int) * (2199023255552 : Int) = (-8258403309 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) = N3.frac (-8258403309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P02AtanValue.lo = N3.frac (-2176130735) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P02AtanValue.hi = N3.frac (-2176130733) (1099511627776) := by simp only [q11EdgeS005G018082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-8258403309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2207281658861 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2207281658861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-38882906996566796891 : Int) * (-2207281658861 : Int) * (43364531978545266004592856924160000 : Int) = (85825527456719942673359737401151 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) - (1 : Rat))) = N3.frac (85825527456719942673359737401151) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-2176130735 : Int) * (33878540608238489066088169472 : Int) = (-66800238378483051551953125 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.lo) = N3.frac (-66800238378483051551953125) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((85825527456719942673359737401151 : Int) * 33878540608238489066088169472 + (-66800238378483051551953125 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (321222332261636686859737401151 : Int) * 43364531978545266004592856924160000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.lo)) = N3.frac (321222332261636686859737401151) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-8258403311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2207281658863 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2207281658863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-38882906996566796891 : Int) * (-2207281658863 : Int) * (43364531978545266004592856924160000 : Int) = (85825527456797708487352870994933 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) - (1 : Rat))) = N3.frac (85825527456797708487352870994933) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-2176130733 : Int) * (33878540608238489066088169472 : Int) = (-66800238317089462183359375 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.hi) = N3.frac (-66800238317089462183359375) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((85825527456797708487352870994933 : Int) * 33878540608238489066088169472 + (-66800238317089462183359375 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (321222410923196892652870994933 : Int) * 43364531978545266004592856924160000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.hi)) = N3.frac (321222410923196892652870994933) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt79 : (8144621 : Int) * 43364531978545266004592856924160000 ≤ (321222332261636686859737401151 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (321222332261636686859737401151 : Int) * 1099511627776 < ((8144621 : Int)+1) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.lo))) = N3.frac (8144621) 1099511627776 := root129_rdn_cert (8144621 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((8144624 : Int)-1) * 43364531978545266004592856924160000 < (321222410923196892652870994933 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (321222410923196892652870994933 : Int) * 1099511627776 ≤ (8144624 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.hi))) = N3.frac (8144624) 1099511627776 := root129_rup_cert (8144624 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P02.g.lo = N3.frac (8144621) (1099511627776) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (8144621 : Int) * 1099511627776 = (8144621 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.lo))) = q11EdgeS005G018082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P02.g.hi = N3.frac (509039) (68719476736) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8144624 : Int) * 68719476736 = (509039 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P02AtanValue.hi))) = q11EdgeS005G018082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P02.l.lo = N3.frac (-8258403311) (2199023255552) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-8258403311 : Int) * 2199023255552 = (-8258403311 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.lo) = q11EdgeS005G018082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P02.l.hi = N3.frac (-8258403309) (2199023255552) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-8258403309 : Int) * 2199023255552 = (-8258403309 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P02LogValue.hi) = q11EdgeS005G018082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P02.a.lo = N3.frac (-2176130735) (1099511627776) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-2176130735 : Int) * 1099511627776 = (-2176130735 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P02AtanValue.lo = q11EdgeS005G018082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P02.a.hi = N3.frac (-2176130733) (1099511627776) := by simp only [q11EdgeS005G018082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-2176130733 : Int) * 1099511627776 = (-2176130733 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P02AtanValue.hi = q11EdgeS005G018082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P02_exact : edge (q11EdgeS005G018082X - pinnedEdge 2) q11EdgeS005G018082Y = q11EdgeS005G018082P02 := by
  rw [q11EdgeS005G018082P02U_exact]
  exact q11EdgeS005G018082P02AtU_exact

end Li2Lean.P0.Q11Data
end
