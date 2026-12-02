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

def q11EdgeS005G018082F02U : Rat := ((59120835212027887818109 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082F02LogArgument : Rat := ((3881236452481050157885892114638614880668335881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082F02AtanArgument : Rat := ((59120835212027887818109 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082F02U_exact : q11EdgeS005G018082X + frequencyEdge 2 = q11EdgeS005G018082F02U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 2 + (5 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (59120835212027887818109 : Int) * 19719906039674818205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X + frequencyEdge 2) = N3.frac (59120835212027887818109) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082F02U = N3.frac (59120835212027887818109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (59120835212027887818109 : Int) * 19719906039674818205000 = (59120835212027887818109 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X + frequencyEdge 2) = q11EdgeS005G018082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082F02LogArgument_exact : q11EdgeS005G018082F02U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082F02LogArgument := by
  have hBridge1 : q11EdgeS005G018082F02U = N3.frac (59120835212027887818109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59120835212027887818109 : Int) * (59120835212027887818109 : Int) * (388874694213603372713468659599799422025000000 : Int) = (3495273156167756587141689614638614880668335881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02U * q11EdgeS005G018082F02U) = N3.frac (3495273156167756587141689614638614880668335881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02U ^ 2) = (q11EdgeS005G018082F02U * q11EdgeS005G018082F02U) := pow_two q11EdgeS005G018082F02U
  have hBridge8 : (q11EdgeS005G018082F02U ^ 2) = N3.frac (3495273156167756587141689614638614880668335881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3495273156167756587141689614638614880668335881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (3881236452481050157885892114638614880668335881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082F02U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (3881236452481050157885892114638614880668335881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082F02LogArgument = N3.frac (3881236452481050157885892114638614880668335881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3881236452481050157885892114638614880668335881 : Int) * 388874694213603372713468659599799422025000000 = (3881236452481050157885892114638614880668335881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082F02U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082F02AtanArgument_exact : q11EdgeS005G018082F02U / q11EdgeS005G018082Y = q11EdgeS005G018082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G018082F02U = N3.frac (59120835212027887818109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59120835212027887818109 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (59120835212027887818109 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02U / q11EdgeS005G018082Y) = N3.frac (59120835212027887818109) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082F02AtanArgument = N3.frac (59120835212027887818109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59120835212027887818109 : Int) * 19645948597950000000000 = (59120835212027887818109 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F02U / q11EdgeS005G018082Y) = q11EdgeS005G018082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082F02LogK : Int := 3
def q11EdgeS005G018082F02LogDown : Rat := ((171466890281 : Rat) / 137438953472)
def q11EdgeS005G018082F02LogUp : Rat := ((1371735122249 : Rat) / 1099511627776)
def q11EdgeS005G018082F02LogY : Rat := ((34027936809 : Rat) / 308905843753)
theorem q11EdgeS005G018082F02LogK_exact : logRed q11EdgeS005G018082F02LogArgument = q11EdgeS005G018082F02LogK := by
  have hBridge1 : q11EdgeS005G018082F02LogArgument = N3.frac (3881236452481050157885892114638614880668335881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-77892420228441104009788925253970198753873479 : Int) * 3881236452481050157885892114638614880668335881 + (777419835389284657883706795917021808383254150 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082F02LogArgument.num = (3881236452481050157885892114638614880668335881 : Int) ∧ q11EdgeS005G018082F02LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (-77892420228441104009788925253970198753873479) (777419835389284657883706795917021808383254150) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3881236452481050157885892114638614880668335881 := by decide +kernel
  have hInt6 : (3881236452481050157885892114638614880668335881 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3881236452481050157885892114638614880668335881 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3110997553708826981707749276798395376200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3881236452481050157885892114638614880668335881 : Int) * 1 * (3110997553708826981707749276798395376200000000 : Int) = (3881236452481050157885892114638614880668335881 : Int) * 388874694213603372713468659599799422025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F02LogArgument / pow2z (3 : Int)) = N3.frac (3881236452481050157885892114638614880668335881) (3110997553708826981707749276798395376200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3110997553708826981707749276798395376200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3881236452481050157885892114638614880668335881 : Int) * 3 ≤ (4 : Int) * 3110997553708826981707749276798395376200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3110997553708826981707749276798395376200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3110997553708826981707749276798395376200000000 ≤ (3881236452481050157885892114638614880668335881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 148 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3881236452481050157885892114638614880668335881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G018082F02LogDown_exact : rdn (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK) = q11EdgeS005G018082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogArgument = N3.frac (3881236452481050157885892114638614880668335881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3110997553708826981707749276798395376200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3881236452481050157885892114638614880668335881 : Int) * 1 * (3110997553708826981707749276798395376200000000 : Int) = (3881236452481050157885892114638614880668335881 : Int) * 388874694213603372713468659599799422025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK) = N3.frac (3881236452481050157885892114638614880668335881) (3110997553708826981707749276798395376200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3110997553708826981707749276798395376200000000 : Nat) := by decide +kernel
  have hInt17 : (1371735122248 : Int) * 3110997553708826981707749276798395376200000000 ≤ (3881236452481050157885892114638614880668335881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3881236452481050157885892114638614880668335881 : Int) * 1099511627776 < ((1371735122248 : Int)+1) * 3110997553708826981707749276798395376200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK)) = N3.frac (1371735122248) 1099511627776 := root129_rdn_cert (1371735122248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F02LogDown = N3.frac (171466890281) (137438953472) := by simp only [q11EdgeS005G018082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1371735122248 : Int) * 137438953472 = (171466890281 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK)) = q11EdgeS005G018082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F02LogUp_exact : rup (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK) = q11EdgeS005G018082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogArgument = N3.frac (3881236452481050157885892114638614880668335881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3110997553708826981707749276798395376200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3881236452481050157885892114638614880668335881 : Int) * 1 * (3110997553708826981707749276798395376200000000 : Int) = (3881236452481050157885892114638614880668335881 : Int) * 388874694213603372713468659599799422025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK) = N3.frac (3881236452481050157885892114638614880668335881) (3110997553708826981707749276798395376200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3110997553708826981707749276798395376200000000 : Nat) := by decide +kernel
  have hInt17 : ((1371735122249 : Int)-1) * 3110997553708826981707749276798395376200000000 < (3881236452481050157885892114638614880668335881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3881236452481050157885892114638614880668335881 : Int) * 1099511627776 ≤ (1371735122249 : Int) * 3110997553708826981707749276798395376200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK)) = N3.frac (1371735122249) 1099511627776 := root129_rup_cert (1371735122249 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F02LogUp = N3.frac (1371735122249) (1099511627776) := by simp only [q11EdgeS005G018082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1371735122249 : Int) * 1099511627776 = (1371735122249 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082F02LogArgument / pow2z q11EdgeS005G018082F02LogK)) = q11EdgeS005G018082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F02LogY_exact : logCoordinate q11EdgeS005G018082F02LogDown = q11EdgeS005G018082F02LogY := by
  have hBridge1 : q11EdgeS005G018082F02LogDown = N3.frac (171466890281) (137438953472) := by simp only [q11EdgeS005G018082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((171466890281 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (34027936809 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082F02LogDown - (1 : Rat)) = N3.frac (34027936809) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((171466890281 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (308905843753 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F02LogDown + (1 : Rat)) = N3.frac (308905843753) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34027936809 : Int) * 137438953472 * (308905843753 : Int) = (34027936809 : Int) * 137438953472 * (308905843753 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082F02LogDown - (1 : Rat)) / (q11EdgeS005G018082F02LogDown + (1 : Rat))) = N3.frac (34027936809) (308905843753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082F02LogDown = ((q11EdgeS005G018082F02LogDown - (1 : Rat)) / (q11EdgeS005G018082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082F02LogDown = N3.frac (34027936809) (308905843753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34027936809 : Int) * 308905843753 = (34027936809 : Int) * 308905843753 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082F02LogDown = q11EdgeS005G018082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082F02LogH0 : Rat := ((3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748 : Rat) / 3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865)
def q11EdgeS005G018082F02LogH1 : Rat := ((32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729 : Rat) / 95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955)
def q11EdgeS005G018082F02LogH2 : Rat := ((67488696849315688426772016542669607538986483617637114509356823194445408 : Rat) / 334516446414001777463524759392213574313524982146020758647877096764655665)
def q11EdgeS005G018082F02LogH3 : Rat := ((101115350562302617999404823814018579926036754455 : Rat) / 701124626888312752198926287863928408902012256237)
def q11EdgeS005G018082F02LogH4 : Rat := ((1060072127703577014297428 : Rat) / 9446859210170532063375891)
def q11EdgeS005G018082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F02LogP1 : Rat := ((1157900483477297102481 : Rat) / 95422820304752849125009)
def q11EdgeS005G018082F02LogP2 : Rat := ((1340733529636958380222313320682758216355361 : Rat) / 9105514634913152625960081660570498816909250081)
def q11EdgeS005G018082F02LogP3 : Rat := ((1552436002180857152005158416126000873074900866820872509530750641 : Rat) / 868873886789615006398765608810944348866298654924729243241239212375729)
def q11EdgeS005G018082F02LogP4 : Rat := ((1797566397492776755288887864100839290974180890593733385886995989417793940918233440321 : Rat) / 82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561)
def q11EdgeS005G018082F02LogP5 : Rat := ((2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401 : Rat) / 7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049)
def q11EdgeS005G018082F02LogP6 : Rat := ((2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881 : Rat) / 754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441)
theorem q11EdgeS005G018082F02LogH6_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 6 0 = q11EdgeS005G018082F02LogH6 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082F02LogH5_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 5 1 = q11EdgeS005G018082F02LogH5 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1157900483477297102481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95422820304752849125009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH6)) = q11EdgeS005G018082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 5 0 q11EdgeS005G018082F02LogH6 q11EdgeS005G018082F02LogH5 q11EdgeS005G018082F02LogH6_exact hBridge32
theorem q11EdgeS005G018082F02LogH4_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 4 2 = q11EdgeS005G018082F02LogH4 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH4 = N3.frac (1060072127703577014297428) (9446859210170532063375891) := by simp only [q11EdgeS005G018082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1049651023352281340375099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1157900483477297102481 : Int) * (1 : Int) * (1049651023352281340375099 : Int) = (1157900483477297102481 : Int) * 95422820304752849125009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH5) = N3.frac (1157900483477297102481) (1049651023352281340375099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1049651023352281340375099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9446859210170532063375891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1049651023352281340375099 + (1157900483477297102481 : Int) * 9) * (9446859210170532063375891 : Int) = (1060072127703577014297428 : Int) * 9 * 1049651023352281340375099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH5)) = N3.frac (1060072127703577014297428) (9446859210170532063375891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9446859210170532063375891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9446859210170532063375891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1060072127703577014297428 : Int) * 9446859210170532063375891 = (1060072127703577014297428 : Int) * 9446859210170532063375891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH5)) = q11EdgeS005G018082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 4 1 q11EdgeS005G018082F02LogH5 q11EdgeS005G018082F02LogH4 q11EdgeS005G018082F02LogH5_exact hBridge32
theorem q11EdgeS005G018082F02LogH3_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 3 3 = q11EdgeS005G018082F02LogH3 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH3 = N3.frac (101115350562302617999404823814018579926036754455) (701124626888312752198926287863928408902012256237) := by simp only [q11EdgeS005G018082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F02LogH4 = N3.frac (1060072127703577014297428) (9446859210170532063375891) := by simp only [q11EdgeS005G018082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9446859210170532063375891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (100160660984044678885560898266275486986001750891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1157900483477297102481 : Int) * (1060072127703577014297428 : Int) * (100160660984044678885560898266275486986001750891 : Int) = (136384225465419873406275078249013277147857652 : Int) * 95422820304752849125009 * 9446859210170532063375891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH4) = N3.frac (136384225465419873406275078249013277147857652) (100160660984044678885560898266275486986001750891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (100160660984044678885560898266275486986001750891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (701124626888312752198926287863928408902012256237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 100160660984044678885560898266275486986001750891 + (136384225465419873406275078249013277147857652 : Int) * 7) * (701124626888312752198926287863928408902012256237 : Int) = (101115350562302617999404823814018579926036754455 : Int) * 7 * 100160660984044678885560898266275486986001750891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH4)) = N3.frac (101115350562302617999404823814018579926036754455) (701124626888312752198926287863928408902012256237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701124626888312752198926287863928408902012256237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (701124626888312752198926287863928408902012256237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (101115350562302617999404823814018579926036754455 : Int) * 701124626888312752198926287863928408902012256237 = (101115350562302617999404823814018579926036754455 : Int) * 701124626888312752198926287863928408902012256237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH4)) = q11EdgeS005G018082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 3 2 q11EdgeS005G018082F02LogH4 q11EdgeS005G018082F02LogH3 q11EdgeS005G018082F02LogH4_exact hBridge32
theorem q11EdgeS005G018082F02LogH2_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 2 4 = q11EdgeS005G018082F02LogH2 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH2 = N3.frac (67488696849315688426772016542669607538986483617637114509356823194445408) (334516446414001777463524759392213574313524982146020758647877096764655665) := by simp only [q11EdgeS005G018082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F02LogH3 = N3.frac (101115350562302617999404823814018579926036754455) (701124626888312752198926287863928408902012256237) := by simp only [q11EdgeS005G018082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (701124626888312752198926287863928408902012256237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66903289282800355492704951878442714862704996429204151729575419352931133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1157900483477297102481 : Int) * (101115350562302617999404823814018579926036754455 : Int) * (66903289282800355492704951878442714862704996429204151729575419352931133 : Int) = (117081513303066586813412932845378535256297437686592555956280768302855 : Int) * 95422820304752849125009 * 701124626888312752198926287863928408902012256237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH3) = N3.frac (117081513303066586813412932845378535256297437686592555956280768302855) (66903289282800355492704951878442714862704996429204151729575419352931133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66903289282800355492704951878442714862704996429204151729575419352931133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (334516446414001777463524759392213574313524982146020758647877096764655665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66903289282800355492704951878442714862704996429204151729575419352931133 + (117081513303066586813412932845378535256297437686592555956280768302855 : Int) * 5) * (334516446414001777463524759392213574313524982146020758647877096764655665 : Int) = (67488696849315688426772016542669607538986483617637114509356823194445408 : Int) * 5 * 66903289282800355492704951878442714862704996429204151729575419352931133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH3)) = N3.frac (67488696849315688426772016542669607538986483617637114509356823194445408) (334516446414001777463524759392213574313524982146020758647877096764655665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334516446414001777463524759392213574313524982146020758647877096764655665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (334516446414001777463524759392213574313524982146020758647877096764655665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67488696849315688426772016542669607538986483617637114509356823194445408 : Int) * 334516446414001777463524759392213574313524982146020758647877096764655665 = (67488696849315688426772016542669607538986483617637114509356823194445408 : Int) * 334516446414001777463524759392213574313524982146020758647877096764655665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH3)) = q11EdgeS005G018082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 2 3 q11EdgeS005G018082F02LogH3 q11EdgeS005G018082F02LogH2 q11EdgeS005G018082F02LogH3_exact hBridge32
theorem q11EdgeS005G018082F02LogH1_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 1 5 = q11EdgeS005G018082F02LogH1 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH1 = N3.frac (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729) (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955) := by simp only [q11EdgeS005G018082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F02LogH2 = N3.frac (67488696849315688426772016542669607538986483617637114509356823194445408) (334516446414001777463524759392213574313524982146020758647877096764655665) := by simp only [q11EdgeS005G018082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (334516446414001777463524759392213574313524982146020758647877096764655665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31920502755147777214422421303867617509030479772204136821753224290870161941965264402192425025985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1157900483477297102481 : Int) * (67488696849315688426772016542669607538986483617637114509356823194445408 : Int) * (31920502755147777214422421303867617509030479772204136821753224290870161941965264402192425025985 : Int) = (78145194711075373305233800039395197522602493690193284083231743059235556513967871692135857248 : Int) * 95422820304752849125009 * 334516446414001777463524759392213574313524982146020758647877096764655665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH2) = N3.frac (78145194711075373305233800039395197522602493690193284083231743059235556513967871692135857248) (31920502755147777214422421303867617509030479772204136821753224290870161941965264402192425025985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31920502755147777214422421303867617509030479772204136821753224290870161941965264402192425025985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31920502755147777214422421303867617509030479772204136821753224290870161941965264402192425025985 + (78145194711075373305233800039395197522602493690193284083231743059235556513967871692135857248 : Int) * 3) * (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 : Int) = (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729 : Int) * 3 * 31920502755147777214422421303867617509030479772204136821753224290870161941965264402192425025985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH2)) = N3.frac (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729) (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729 : Int) * 95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 = (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729 : Int) * 95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH2)) = q11EdgeS005G018082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 1 4 q11EdgeS005G018082F02LogH2 q11EdgeS005G018082F02LogH1 q11EdgeS005G018082F02LogH2_exact hBridge32
theorem q11EdgeS005G018082F02LogH0_exact : hsum (q11EdgeS005G018082F02LogY ^ 2) 0 6 = q11EdgeS005G018082F02LogH0 := by
  have hBridge1 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge8 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F02LogH0 = N3.frac (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748) (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865) := by simp only [q11EdgeS005G018082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F02LogH1 = N3.frac (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729) (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955) := by simp only [q11EdgeS005G018082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1157900483477297102481 : Int) * (32154938339281003334338122703985803101598287253274716674002919520047868611507168017268832597729 : Int) * (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) = (12410739549745383511116254586861504365011006524230727711512157500957122065012724027949964518253667124410830653621883 : Int) * 95422820304752849125009 * 95761508265443331643267263911602852527091439316612410465259672872610485825895793206577275077955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH1) = N3.frac (12410739549745383511116254586861504365011006524230727711512157500957122065012724027949964518253667124410830653621883) (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 + (12410739549745383511116254586861504365011006524230727711512157500957122065012724027949964518253667124410830653621883 : Int) * 1) * (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) = (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748 : Int) * 1 * 3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH1)) = N3.frac (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748) (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748 : Int) * 3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 = (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748 : Int) * 3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F02LogY ^ 2) * q11EdgeS005G018082F02LogH1)) = q11EdgeS005G018082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 0 5 q11EdgeS005G018082F02LogH1 q11EdgeS005G018082F02LogH0 q11EdgeS005G018082F02LogH1_exact hBridge32
theorem q11EdgeS005G018082F02LogP0_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F02LogP0 := by
  have hBridge1 : q11EdgeS005G018082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082F02LogP1_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F02LogP1 := by
  have hBridge1 : q11EdgeS005G018082F02LogP1 = N3.frac (1157900483477297102481) (95422820304752849125009) := by simp only [q11EdgeS005G018082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge10 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1157900483477297102481 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 1 * 95422820304752849125009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogP0 * (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1157900483477297102481 : Int) * 95422820304752849125009 = (1157900483477297102481 : Int) * 95422820304752849125009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F02LogP0 * (q11EdgeS005G018082F02LogY ^ 2)) = q11EdgeS005G018082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 0 q11EdgeS005G018082F02LogP0 q11EdgeS005G018082F02LogP1 q11EdgeS005G018082F02LogP0_exact hBridge19
theorem q11EdgeS005G018082F02LogP2_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F02LogP2 := by
  have hBridge1 : q11EdgeS005G018082F02LogP2 = N3.frac (1340733529636958380222313320682758216355361) (9105514634913152625960081660570498816909250081) := by simp only [q11EdgeS005G018082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F02LogP1 = N3.frac (1157900483477297102481) (95422820304752849125009) := by simp only [q11EdgeS005G018082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge10 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge9.trans hBridge8
  have hInt11 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9105514634913152625960081660570498816909250081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1157900483477297102481 : Int) * (1157900483477297102481 : Int) * (9105514634913152625960081660570498816909250081 : Int) = (1340733529636958380222313320682758216355361 : Int) * 95422820304752849125009 * 95422820304752849125009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogP1 * (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (1340733529636958380222313320682758216355361) (9105514634913152625960081660570498816909250081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9105514634913152625960081660570498816909250081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9105514634913152625960081660570498816909250081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1340733529636958380222313320682758216355361 : Int) * 9105514634913152625960081660570498816909250081 = (1340733529636958380222313320682758216355361 : Int) * 9105514634913152625960081660570498816909250081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F02LogP1 * (q11EdgeS005G018082F02LogY ^ 2)) = q11EdgeS005G018082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 1 q11EdgeS005G018082F02LogP1 q11EdgeS005G018082F02LogP2 q11EdgeS005G018082F02LogP1_exact hBridge19
theorem q11EdgeS005G018082F02LogP3_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F02LogP3 := by
  have hBridge1 : q11EdgeS005G018082F02LogP3 = N3.frac (1552436002180857152005158416126000873074900866820872509530750641) (868873886789615006398765608810944348866298654924729243241239212375729) := by simp only [q11EdgeS005G018082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F02LogP2 = N3.frac (1340733529636958380222313320682758216355361) (9105514634913152625960081660570498816909250081) := by simp only [q11EdgeS005G018082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge10 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge9.trans hBridge8
  have hInt11 : (9105514634913152625960081660570498816909250081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (868873886789615006398765608810944348866298654924729243241239212375729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1340733529636958380222313320682758216355361 : Int) * (1157900483477297102481 : Int) * (868873886789615006398765608810944348866298654924729243241239212375729 : Int) = (1552436002180857152005158416126000873074900866820872509530750641 : Int) * 9105514634913152625960081660570498816909250081 * 95422820304752849125009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogP2 * (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (1552436002180857152005158416126000873074900866820872509530750641) (868873886789615006398765608810944348866298654924729243241239212375729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (868873886789615006398765608810944348866298654924729243241239212375729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (868873886789615006398765608810944348866298654924729243241239212375729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1552436002180857152005158416126000873074900866820872509530750641 : Int) * 868873886789615006398765608810944348866298654924729243241239212375729 = (1552436002180857152005158416126000873074900866820872509530750641 : Int) * 868873886789615006398765608810944348866298654924729243241239212375729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F02LogP2 * (q11EdgeS005G018082F02LogY ^ 2)) = q11EdgeS005G018082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 2 q11EdgeS005G018082F02LogP2 q11EdgeS005G018082F02LogP3 q11EdgeS005G018082F02LogP2_exact hBridge19
theorem q11EdgeS005G018082F02LogP4_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F02LogP4 := by
  have hBridge1 : q11EdgeS005G018082F02LogP4 = N3.frac (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321) (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561) := by simp only [q11EdgeS005G018082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F02LogP3 = N3.frac (1552436002180857152005158416126000873074900866820872509530750641) (868873886789615006398765608810944348866298654924729243241239212375729) := by simp only [q11EdgeS005G018082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge10 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge9.trans hBridge8
  have hInt11 : (868873886789615006398765608810944348866298654924729243241239212375729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1552436002180857152005158416126000873074900866820872509530750641 : Int) * (1157900483477297102481 : Int) * (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 : Int) = (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321 : Int) * 868873886789615006398765608810944348866298654924729243241239212375729 * 95422820304752849125009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogP3 * (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321) (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321 : Int) * 82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 = (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321 : Int) * 82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F02LogP3 * (q11EdgeS005G018082F02LogY ^ 2)) = q11EdgeS005G018082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 3 q11EdgeS005G018082F02LogP3 q11EdgeS005G018082F02LogP4 q11EdgeS005G018082F02LogP3_exact hBridge19
theorem q11EdgeS005G018082F02LogP5_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F02LogP5 := by
  have hBridge1 : q11EdgeS005G018082F02LogP5 = N3.frac (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401) (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049) := by simp only [q11EdgeS005G018082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F02LogP4 = N3.frac (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321) (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561) := by simp only [q11EdgeS005G018082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge10 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge9.trans hBridge8
  have hInt11 : (82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1797566397492776755288887864100839290974180890593733385886995989417793940918233440321 : Int) * (1157900483477297102481 : Int) * (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 : Int) = (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401 : Int) * 82910396766617603154343951438617188335144103304426329407151231924338082966143543901798506561 * 95422820304752849125009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogP4 * (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401) (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401 : Int) * 7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 = (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401 : Int) * 7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F02LogP4 * (q11EdgeS005G018082F02LogY ^ 2)) = q11EdgeS005G018082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 4 q11EdgeS005G018082F02LogP4 q11EdgeS005G018082F02LogP5 q11EdgeS005G018082F02LogP4_exact hBridge19
theorem q11EdgeS005G018082F02LogP6_exact : (q11EdgeS005G018082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F02LogP6 := by
  have hBridge1 : q11EdgeS005G018082F02LogP6 = N3.frac (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881) (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441) := by simp only [q11EdgeS005G018082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F02LogP5 = N3.frac (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401) (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049) := by simp only [q11EdgeS005G018082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge10 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge9.trans hBridge8
  have hInt11 : (7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2081403000739429427000687910801575145356637085730069039154527052386023136830076750197828500649373534536401 : Int) * (1157900483477297102481 : Int) * (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 : Int) = (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881 : Int) * 7911543892056713191340043540451714890968175234574507238441566124119216425683733058663611528383431398029871795684049 * 95422820304752849125009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F02LogP5 * (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881) (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881 : Int) * 754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 = (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881 : Int) * 754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F02LogP5 * (q11EdgeS005G018082F02LogY ^ 2)) = q11EdgeS005G018082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02LogY ^ 2) 5 q11EdgeS005G018082F02LogP5 q11EdgeS005G018082F02LogP6 q11EdgeS005G018082F02LogP5_exact hBridge19
def q11EdgeS005G018082F02LogPositive : QI := ⟨((2529593500439 : Rat) / 1099511627776), ((2529593500443 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F02LogPositive_exact : logPos q11EdgeS005G018082F02LogArgument q11EdgeS005G018082F02LogK = q11EdgeS005G018082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082F02LogArgument q11EdgeS005G018082F02LogK q11EdgeS005G018082F02LogDown q11EdgeS005G018082F02LogUp q11EdgeS005G018082F02LogY q11EdgeS005G018082F02LogH0 q11EdgeS005G018082F02LogP6 q11EdgeS005G018082F02LogPositive
    q11EdgeS005G018082F02LogDown_exact q11EdgeS005G018082F02LogUp_exact q11EdgeS005G018082F02LogY_exact q11EdgeS005G018082F02LogH0_exact q11EdgeS005G018082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F02LogDown = N3.frac (171466890281) (137438953472) := by simp only [q11EdgeS005G018082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F02LogUp = N3.frac (1371735122249) (1099511627776) := by simp only [q11EdgeS005G018082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F02LogY = N3.frac (34027936809) (308905843753) := by simp only [q11EdgeS005G018082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082F02LogH0 = N3.frac (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748) (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865) := by simp only [q11EdgeS005G018082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F02LogP6 = N3.frac (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881) (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441) := by simp only [q11EdgeS005G018082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (171466890281 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (308905843753 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 308905843753 ≤ (34027936809 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34027936809 : Int) * (3058355137991579962177033017660771737387758471835416014511515115286855445953249951613440402945874755365911471991980748 : Int) * (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) = (104069515375057958127030689596067321678003788009769942390024463345829467023214704121684457626529723622819569241631294247688553132 : Int) * 308905843753 * 3045944398441834578665916763073910233022747465311185286800002957785898323888237227585490438427621088241500641338358865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0) = N3.frac (104069515375057958127030689596067321678003788009769942390024463345829467023214704121684457626529723622819569241631294247688553132) (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (104069515375057958127030689596067321678003788009769942390024463345829467023214704121684457626529723622819569241631294247688553132 : Int) * (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) = (208139030750115916254061379192134643356007576019539884780048926691658934046429408243368915253059447245639138483262588495377106264 : Int) * 1 * 940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) = N3.frac (208139030750115916254061379192134643356007576019539884780048926691658934046429408243368915253059447245639138483262588495377106264) (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (233205943334247938040553488916523887920667556919144853052091781301245360805820624078975206680663445988172217222101232693707238746963527694631375688073 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34027936809 : Int) * (2410057540867282312016698139246019224188602487832068630461602730478885992702499498692758194575343816185222513943752780921910881 : Int) * (233205943334247938040553488916523887920667556919144853052091781301245360805820624078975206680663445988172217222101232693707238746963527694631375688073 : Int) = (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * 308905843753 * 754941831144892714730712538591564764805110174043865178675371646365039819246622797569640792164374597111127307479976577073956079912268281441 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) = N3.frac (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729) (233205943334247938040553488916523887920667556919144853052091781301245360805820624078975206680663445988172217222101232693707238746963527694631375688073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (308905843753 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (34027936809 : Int) * (34027936809 : Int) * (95422820304752849125009 : Int) = (1157900483477297102481 : Int) * 308905843753 * 308905843753 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) = N3.frac (1157900483477297102481) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082F02LogY ^ 2) = (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogY) := pow_two q11EdgeS005G018082F02LogY
  have hBridge38 : (q11EdgeS005G018082F02LogY ^ 2) = N3.frac (1157900483477297102481) (95422820304752849125009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 95422820304752849125009 - (1157900483477297102481 : Int) * 1) * (95422820304752849125009 : Int) = (94264919821275552022528 : Int) * 1 * 95422820304752849125009 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2)) = N3.frac (94264919821275552022528) (95422820304752849125009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (233205943334247938040553488916523887920667556919144853052091781301245360805820624078975206680663445988172217222101232693707238746963527694631375688073 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (95422820304752849125009 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (230376124705180912467231586221790750572372543272942007964705518286776272282783105240848057198746277589333240150520144233862959143771926331193206767616 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (94264919821275552022528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * 95422820304752849125009 * (230376124705180912467231586221790750572372543272942007964705518286776272282783105240848057198746277589333240150520144233862959143771926331193206767616 : Int) = (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * 233205943334247938040553488916523887920667556919144853052091781301245360805820624078975206680663445988172217222101232693707238746963527694631375688073 * (94264919821275552022528 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))) = N3.frac (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729) (230376124705180912467231586221790750572372543272942007964705518286776272282783105240848057198746277589333240150520144233862959143771926331193206767616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (230376124705180912467231586221790750572372543272942007964705518286776272282783105240848057198746277589333240150520144233862959143771926331193206767616 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * (115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 : Int) = (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * 1 * 230376124705180912467231586221790750572372543272942007964705518286776272282783105240848057198746277589333240150520144233862959143771926331193206767616 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2)))) = N3.frac (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729) (115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G018082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G018082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G018082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1371735122249 : Int) * 137438953472 - (171466890281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082F02LogUp - q11EdgeS005G018082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1371735122248 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (171466890281 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1371735122248 : Int) = (1 : Int) * 1099511627776 * (171466890281 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082F02LogUp - q11EdgeS005G018082F02LogDown) / q11EdgeS005G018082F02LogDown) = N3.frac (1) (1371735122248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((208139030750115916254061379192134643356007576019539884780048926691658934046429408243368915253059447245639138483262588495377106264 : Int) * 115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 - (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * 940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345) * (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) = (9810104522637268156520555260662736160291054975268253453251904229209698429536603745766518299965835138628482530829167648910897593546818712751010544247031 : Int) * 940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 * 115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) = N3.frac (9810104522637268156520555260662736160291054975268253453251904229209698429536603745766518299965835138628482530829167648910897593546818712751010544247031) (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((9810104522637268156520555260662736160291054975268253453251904229209698429536603745766518299965835138628482530829167648910897593546818712751010544247031 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080) * (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 : Int) = (9730142467293454974215916657620240738075362268046488371705545313503547994993601002783482847222492082523036775887693447480062218230534886784034793861482911514486573383 : Int) * 44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogK : Rat) * L2.lo)) = N3.frac (9730142467293454974215916657620240738075362268046488371705545313503547994993601002783482847222492082523036775887693447480062218230534886784034793861482911514486573383) (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((208139030750115916254061379192134643356007576019539884780048926691658934046429408243368915253059447245639138483262588495377106264 : Int) * 115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 + (82009285706685817568867625635091425065488969753969822761098590213597390868395888077871353950926725966599663144082141009528804222197518729 : Int) * 940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345) * (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) = (9810104522700415306514703340190764232030075372568679959962460992735744344001073736735183133785796081170696109823449389531840842124155892002102633668361 : Int) * 940910024425398929016046270800612834432872649414193789727474207037748562465764396459121410822798186883816822643516376357132420345 * 115188062352590456233615793110895375286186271636471003982352759143388136141391552620424028599373138794666620075260072116931479571885963165596603383808 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) = N3.frac (9810104522700415306514703340190764232030075372568679959962460992735744344001073736735183133785796081170696109823449389531840842124155892002102633668361) (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1371735122248 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((9810104522700415306514703340190764232030075372568679959962460992735744344001073736735183133785796081170696109823449389531840842124155892002102633668361 : Int) * 1371735122248 + (1 : Int) * 44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080) * (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) = (9810104522732744728781788536925782985568566507453856365854995679816430763776359041641274903405260918453714499134442104771109122947310382895887433965321 : Int) * 44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 * 1371735122248 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogUp - q11EdgeS005G018082F02LogDown) / q11EdgeS005G018082F02LogDown)) = N3.frac (9810104522732744728781788536925782985568566507453856365854995679816430763776359041641274903405260918453714499134442104771109122947310382895887433965321) (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((9810104522732744728781788536925782985568566507453856365854995679816430763776359041641274903405260918453714499134442104771109122947310382895887433965321 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080) * (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 : Int) = (9730142467302560329707008909233885223761410563375457094149949590765935875685069502223234462811894569619997007796258056165369861700099043644379942770462164087143593657 : Int) * 44347404005747325649942080347694719485181714580041336533205812270204432414435747758863251010758658435946648728975127765018619635176095818754692302766080 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogUp - q11EdgeS005G018082F02LogDown) / q11EdgeS005G018082F02LogDown)) + ((q11EdgeS005G018082F02LogK : Rat) * L2.hi)) = N3.frac (9730142467302560329707008909233885223761410563375457094149949590765935875685069502223234462811894569619997007796258056165369861700099043644379942770462164087143593657) (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2529593500439 : Int) * 4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 ≤ (9730142467293454974215916657620240738075362268046488371705545313503547994993601002783482847222492082523036775887693447480062218230534886784034793861482911514486573383 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (9730142467293454974215916657620240738075362268046488371705545313503547994993601002783482847222492082523036775887693447480062218230534886784034793861482911514486573383 : Int) * 1099511627776 < ((2529593500439 : Int)+1) * 4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogK : Rat) * L2.lo))) = N3.frac (2529593500439) 1099511627776 := root129_rdn_cert (2529593500439 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2529593500443 : Int)-1) * 4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 < (9730142467302560329707008909233885223761410563375457094149949590765935875685069502223234462811894569619997007796258056165369861700099043644379942770462164087143593657 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (9730142467302560329707008909233885223761410563375457094149949590765935875685069502223234462811894569619997007796258056165369861700099043644379942770462164087143593657 : Int) * 1099511627776 ≤ (2529593500443 : Int) * 4229298019957287373537261996049377392309352357868322041817265727062648049777579093824696637225976794809975502870095039846288646237954694629163008000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogUp - q11EdgeS005G018082F02LogDown) / q11EdgeS005G018082F02LogDown)) + ((q11EdgeS005G018082F02LogK : Rat) * L2.hi))) = N3.frac (2529593500443) 1099511627776 := root129_rup_cert (2529593500443 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082F02LogPositive.lo = N3.frac (2529593500439) (1099511627776) := by simp only [q11EdgeS005G018082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082F02LogPositive.hi = N3.frac (2529593500443) (1099511627776) := by simp only [q11EdgeS005G018082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2529593500439 : Int) * 1099511627776 = (2529593500439 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogK : Rat) * L2.lo))) = q11EdgeS005G018082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2529593500443 : Int) * 1099511627776 = (2529593500443 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082F02LogY * q11EdgeS005G018082F02LogP6) / ((1 : Rat) - (q11EdgeS005G018082F02LogY ^ 2))))) + ((q11EdgeS005G018082F02LogUp - q11EdgeS005G018082F02LogDown) / q11EdgeS005G018082F02LogDown)) + ((q11EdgeS005G018082F02LogK : Rat) * L2.hi))) = q11EdgeS005G018082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082F02LogValue : QI := ⟨((2529593500439 : Rat) / 1099511627776), ((2529593500443 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F02LogValue_exact : logI q11EdgeS005G018082F02LogArgument = q11EdgeS005G018082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082F02LogArgument q11EdgeS005G018082F02LogK q11EdgeS005G018082F02LogPositive q11EdgeS005G018082F02LogValue q11EdgeS005G018082F02LogK_exact q11EdgeS005G018082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F02LogArgument = N3.frac (3881236452481050157885892114638614880668335881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (3881236452481050157885892114638614880668335881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F02LogPositive.lo = N3.frac (2529593500439) (1099511627776) := by simp only [q11EdgeS005G018082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082F02LogPositive.hi = N3.frac (2529593500443) (1099511627776) := by simp only [q11EdgeS005G018082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082F02LogValue.lo = N3.frac (2529593500439) (1099511627776) := by simp only [q11EdgeS005G018082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082F02LogValue.hi = N3.frac (2529593500443) (1099511627776) := by simp only [q11EdgeS005G018082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2529593500439 : Int) * 1099511627776 = (2529593500439 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F02LogPositive.lo = q11EdgeS005G018082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2529593500443 : Int) * 1099511627776 = (2529593500443 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082F02LogPositive.hi = q11EdgeS005G018082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082F02AtanMagnitude : Rat := ((59120835212027887818109 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082F02AtanReduced : Rat := ((19645948597950000000000 : Rat) / 59120835212027887818109)
def q11EdgeS005G018082F02AtanRatio : Rat := ((19462959179772112181891 : Rat) / 256129289446061551272436)
def q11EdgeS005G018082F02AtanDown : Rat := ((20887644259 : Rat) / 274877906944)
def q11EdgeS005G018082F02AtanUp : Rat := ((83550577037 : Rat) / 1099511627776)
def q11EdgeS005G018082F02AtanIndex : Nat := 1
theorem q11EdgeS005G018082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082F02AtanArgument = q11EdgeS005G018082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082F02AtanArgument = N3.frac (59120835212027887818109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 19645948597950000000000 ≤ (59120835212027887818109 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082F02AtanMagnitude = N3.frac (59120835212027887818109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (59120835212027887818109 : Int) * 19645948597950000000000 = (59120835212027887818109 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F02AtanArgument = q11EdgeS005G018082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082F02AtanMagnitude = q11EdgeS005G018082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G018082F02AtanMagnitude = N3.frac (59120835212027887818109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 19645948597950000000000 < (59120835212027887818109 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 19645948597950000000000 * (59120835212027887818109 : Int) = (19645948597950000000000 : Int) * 1 * (59120835212027887818109 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G018082F02AtanMagnitude) = N3.frac (19645948597950000000000) (59120835212027887818109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G018082F02AtanReduced = N3.frac (19645948597950000000000) (59120835212027887818109) := by simp only [q11EdgeS005G018082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (19645948597950000000000 : Int) * 59120835212027887818109 = (19645948597950000000000 : Int) * 59120835212027887818109 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G018082F02AtanMagnitude) = q11EdgeS005G018082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G018082F02AtanIndex_exact : atIdx q11EdgeS005G018082F02AtanReduced = q11EdgeS005G018082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G018082F02AtanReduced = N3.frac (19645948597950000000000) (59120835212027887818109) := by simp only [q11EdgeS005G018082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (59120835212027887818109 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 59120835212027887818109 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (59120835212027887818109 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (19645948597950000000000 : Int) * 8 < (3 : Int) * 59120835212027887818109 := by decide +kernel
  have hBridge25 : q11EdgeS005G018082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G018082F02AtanIndex]
theorem q11EdgeS005G018082F02AtanRatio_exact : (q11EdgeS005G018082F02AtanReduced - (q11EdgeS005G018082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082F02AtanReduced * ((q11EdgeS005G018082F02AtanIndex : Rat) / 4)) = q11EdgeS005G018082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G018082F02AtanReduced = N3.frac (19645948597950000000000) (59120835212027887818109) := by simp only [q11EdgeS005G018082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G018082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G018082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (236483340848111551272436 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19645948597950000000000 : Int) * 4 - (1 : Int) * 59120835212027887818109) * (236483340848111551272436 : Int) = (19462959179772112181891 : Int) * 59120835212027887818109 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082F02AtanReduced - ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (19462959179772112181891) (236483340848111551272436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19645948597950000000000 : Int) * (1 : Int) * (59120835212027887818109 : Int) = (4911487149487500000000 : Int) * 59120835212027887818109 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F02AtanReduced * ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4911487149487500000000) (59120835212027887818109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 59120835212027887818109 + (4911487149487500000000 : Int) * 1) * (59120835212027887818109 : Int) = (64032322361515387818109 : Int) * 1 * 59120835212027887818109 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082F02AtanReduced * ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (64032322361515387818109) (59120835212027887818109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236483340848111551272436 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (59120835212027887818109 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (256129289446061551272436 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64032322361515387818109 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (19462959179772112181891 : Int) * 59120835212027887818109 * (256129289446061551272436 : Int) = (19462959179772112181891 : Int) * 236483340848111551272436 * (64032322361515387818109 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082F02AtanReduced - ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F02AtanReduced * ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19462959179772112181891) (256129289446061551272436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082F02AtanRatio = N3.frac (19462959179772112181891) (256129289446061551272436) := by simp only [q11EdgeS005G018082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (256129289446061551272436 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (256129289446061551272436 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (19462959179772112181891 : Int) * 256129289446061551272436 = (19462959179772112181891 : Int) * 256129289446061551272436 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082F02AtanReduced - ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F02AtanReduced * ((q11EdgeS005G018082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082F02AtanDown_exact : rdn q11EdgeS005G018082F02AtanRatio = q11EdgeS005G018082F02AtanDown := by
  have hBridge1 : q11EdgeS005G018082F02AtanRatio = N3.frac (19462959179772112181891) (256129289446061551272436) := by simp only [q11EdgeS005G018082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (256129289446061551272436 : Nat) := by decide +kernel
  have hInt3 : (83550577036 : Int) * 256129289446061551272436 ≤ (19462959179772112181891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19462959179772112181891 : Int) * 1099511627776 < ((83550577036 : Int)+1) * 256129289446061551272436 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082F02AtanRatio) = N3.frac (83550577036) 1099511627776 := root129_rdn_cert (83550577036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (83550577036 : Int) * 274877906944 = (20887644259 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082F02AtanRatio) = q11EdgeS005G018082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082F02AtanUp_exact : rup q11EdgeS005G018082F02AtanRatio = q11EdgeS005G018082F02AtanUp := by
  have hBridge1 : q11EdgeS005G018082F02AtanRatio = N3.frac (19462959179772112181891) (256129289446061551272436) := by simp only [q11EdgeS005G018082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (256129289446061551272436 : Nat) := by decide +kernel
  have hInt3 : ((83550577037 : Int)-1) * 256129289446061551272436 < (19462959179772112181891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19462959179772112181891 : Int) * 1099511627776 ≤ (83550577037 : Int) * 256129289446061551272436 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082F02AtanRatio) = N3.frac (83550577037) 1099511627776 := root129_rup_cert (83550577037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F02AtanUp = N3.frac (83550577037) (1099511627776) := by simp only [q11EdgeS005G018082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (83550577037 : Int) * 1099511627776 = (83550577037 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082F02AtanRatio) = q11EdgeS005G018082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082F02AtanH0 : Rat := ((8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G018082F02AtanH1 : Rat := ((37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G018082F02AtanH2 : Rat := ((297704455466401775912284961652504450278027849543424341493690972494239933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G018082F02AtanH3 : Rat := ((562663741264913042635424507379038807284303631215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G018082F02AtanH4 : Rat := ((827209857840842736678767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G018082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F02AtanP1 : Rat := ((436293682690535659081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G018082F02AtanP2 : Rat := ((190352177555669814982331948946431057764561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G018082F02AtanP3 : Rat := ((83049452553925909940808362209316347687302021839781112659628441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G018082F02AtanP4 : Rat := ((36233951500185247258917149319711036131411621183201367462163212091001800326507522721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G018082F02AtanP5 : Rat := ((15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G018082F02AtanP6 : Rat := ((6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G018082F02AtanH6_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 6 0 = q11EdgeS005G018082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082F02AtanH5_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 5 1 = q11EdgeS005G018082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-436293682690535659081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH6)) = q11EdgeS005G018082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F02AtanDown ^ 2) 5 0 q11EdgeS005G018082F02AtanH6 q11EdgeS005G018082F02AtanH5 q11EdgeS005G018082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_543379498041e1c4 : q11EdgeS005G018082F02AtanH4 = N3.frac (827209857840842736678767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanH4_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 4 2 = q11EdgeS005G018082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH4 = N3.frac (827209857840842736678767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_543379498041e1c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-436293682690535659081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-436293682690535659081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH5) = N3.frac (-436293682690535659081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-436293682690535659081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827209857840842736678767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH5)) = N3.frac (827209857840842736678767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827209857840842736678767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827209857840842736678767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH5)) = q11EdgeS005G018082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F02AtanDown ^ 2) 4 1 q11EdgeS005G018082F02AtanH5 q11EdgeS005G018082F02AtanH4 q11EdgeS005G018082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e5cadfac2ec7cdf : q11EdgeS005G018082F02AtanH3 = N3.frac (562663741264913042635424507379038807284303631215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanH3_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 3 3 = q11EdgeS005G018082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH3 = N3.frac (562663741264913042635424507379038807284303631215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3e5cadfac2ec7cdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F02AtanH4 = N3.frac (827209857840842736678767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_543379498041e1c4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-436293682690535659081 : Int) * (827209857840842736678767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-360906435235295751950962360423038103323433127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH4) = N3.frac (-360906435235295751950962360423038103323433127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-360906435235295751950962360423038103323433127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562663741264913042635424507379038807284303631215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH4)) = N3.frac (562663741264913042635424507379038807284303631215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562663741264913042635424507379038807284303631215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562663741264913042635424507379038807284303631215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH4)) = q11EdgeS005G018082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F02AtanDown ^ 2) 3 2 q11EdgeS005G018082F02AtanH4 q11EdgeS005G018082F02AtanH3 q11EdgeS005G018082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f54ad525a7ec014 : q11EdgeS005G018082F02AtanH2 = N3.frac (297704455466401775912284961652504450278027849543424341493690972494239933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanH2_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 2 4 = q11EdgeS005G018082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH2 = N3.frac (297704455466401775912284961652504450278027849543424341493690972494239933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f54ad525a7ec014
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F02AtanH3 = N3.frac (562663741264913042635424507379038807284303631215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3e5cadfac2ec7cdf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-436293682690535659081 : Int) * (562663741264913042635424507379038807284303631215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-245486635792903626196580326473842926252161562741105235357171589813415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH3) = N3.frac (-245486635792903626196580326473842926252161562741105235357171589813415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-245486635792903626196580326473842926252161562741105235357171589813415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297704455466401775912284961652504450278027849543424341493690972494239933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH3)) = N3.frac (297704455466401775912284961652504450278027849543424341493690972494239933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297704455466401775912284961652504450278027849543424341493690972494239933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297704455466401775912284961652504450278027849543424341493690972494239933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH3)) = q11EdgeS005G018082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F02AtanDown ^ 2) 2 3 q11EdgeS005G018082F02AtanH3 q11EdgeS005G018082F02AtanH2 q11EdgeS005G018082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0d7ab4921cf3df78 : q11EdgeS005G018082F02AtanH1 = N3.frac (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanH1_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 1 5 = q11EdgeS005G018082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH1 = N3.frac (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0d7ab4921cf3df78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F02AtanH2 = N3.frac (297704455466401775912284961652504450278027849543424341493690972494239933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f54ad525a7ec014
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-436293682690535659081 : Int) * (297704455466401775912284961652504450278027849543424341493690972494239933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-129886573228817000470951678533738537172583665642866179616049446742676975854653120610304281573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH2) = N3.frac (-129886573228817000470951678533738537172583665642866179616049446742676975854653120610304281573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-129886573228817000470951678533738537172583665642866179616049446742676975854653120610304281573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH2)) = N3.frac (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH2)) = q11EdgeS005G018082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F02AtanDown ^ 2) 1 4 q11EdgeS005G018082F02AtanH2 q11EdgeS005G018082F02AtanH1 q11EdgeS005G018082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d5d295685a269914 : q11EdgeS005G018082F02AtanH0 = N3.frac (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanH0_exact : hsum (-q11EdgeS005G018082F02AtanDown ^ 2) 0 6 = q11EdgeS005G018082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge8 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (-436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F02AtanH0 = N3.frac (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d5d295685a269914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F02AtanH1 = N3.frac (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0d7ab4921cf3df78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-436293682690535659081 : Int) * (37514538269432485873769924643271569879058552249303635732139826057326289443771809209658879226907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16367356056005733721282026432151426832151987772943310006824611572973146657765441577606721545060148379710004994092467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH1) = N3.frac (-16367356056005733721282026432151426832151987772943310006824611572973146657765441577606721545060148379710004994092467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16367356056005733721282026432151426832151987772943310006824611572973146657765441577606721545060148379710004994092467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH1)) = N3.frac (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F02AtanDown ^ 2)) * q11EdgeS005G018082F02AtanH1)) = q11EdgeS005G018082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F02AtanDown ^ 2) 0 5 q11EdgeS005G018082F02AtanH1 q11EdgeS005G018082F02AtanH0 q11EdgeS005G018082F02AtanH1_exact hBridge33
theorem q11EdgeS005G018082F02AtanP0_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_841a876396efed53 : q11EdgeS005G018082F02AtanP1 = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanP1_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP1 = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_841a876396efed53
  have hBridge2 : q11EdgeS005G018082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge10 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (436293682690535659081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F02AtanP0 * (q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436293682690535659081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (436293682690535659081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F02AtanP0 * (q11EdgeS005G018082F02AtanDown ^ 2)) = q11EdgeS005G018082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02AtanDown ^ 2) 0 q11EdgeS005G018082F02AtanP0 q11EdgeS005G018082F02AtanP1 q11EdgeS005G018082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c91630108306275 : q11EdgeS005G018082F02AtanP2 = N3.frac (190352177555669814982331948946431057764561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanP2_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP2 = N3.frac (190352177555669814982331948946431057764561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7c91630108306275
  have hBridge2 : q11EdgeS005G018082F02AtanP1 = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_841a876396efed53
  have hBridge3 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge10 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436293682690535659081 : Int) * (436293682690535659081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (190352177555669814982331948946431057764561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F02AtanP1 * (q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (190352177555669814982331948946431057764561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190352177555669814982331948946431057764561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (190352177555669814982331948946431057764561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F02AtanP1 * (q11EdgeS005G018082F02AtanDown ^ 2)) = q11EdgeS005G018082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02AtanDown ^ 2) 1 q11EdgeS005G018082F02AtanP1 q11EdgeS005G018082F02AtanP2 q11EdgeS005G018082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_79e3bbad6bdfc25f : q11EdgeS005G018082F02AtanP3 = N3.frac (83049452553925909940808362209316347687302021839781112659628441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanP3_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP3 = N3.frac (83049452553925909940808362209316347687302021839781112659628441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_79e3bbad6bdfc25f
  have hBridge2 : q11EdgeS005G018082F02AtanP2 = N3.frac (190352177555669814982331948946431057764561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7c91630108306275
  have hBridge3 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge10 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190352177555669814982331948946431057764561 : Int) * (436293682690535659081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (83049452553925909940808362209316347687302021839781112659628441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F02AtanP2 * (q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (83049452553925909940808362209316347687302021839781112659628441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83049452553925909940808362209316347687302021839781112659628441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (83049452553925909940808362209316347687302021839781112659628441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F02AtanP2 * (q11EdgeS005G018082F02AtanDown ^ 2)) = q11EdgeS005G018082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02AtanDown ^ 2) 2 q11EdgeS005G018082F02AtanP2 q11EdgeS005G018082F02AtanP3 q11EdgeS005G018082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d00f42c91cc9306a : q11EdgeS005G018082F02AtanP4 = N3.frac (36233951500185247258917149319711036131411621183201367462163212091001800326507522721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanP4_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP4 = N3.frac (36233951500185247258917149319711036131411621183201367462163212091001800326507522721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d00f42c91cc9306a
  have hBridge2 : q11EdgeS005G018082F02AtanP3 = N3.frac (83049452553925909940808362209316347687302021839781112659628441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_79e3bbad6bdfc25f
  have hBridge3 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge10 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83049452553925909940808362209316347687302021839781112659628441 : Int) * (436293682690535659081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (36233951500185247258917149319711036131411621183201367462163212091001800326507522721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F02AtanP3 * (q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (36233951500185247258917149319711036131411621183201367462163212091001800326507522721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36233951500185247258917149319711036131411621183201367462163212091001800326507522721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (36233951500185247258917149319711036131411621183201367462163212091001800326507522721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F02AtanP3 * (q11EdgeS005G018082F02AtanDown ^ 2)) = q11EdgeS005G018082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02AtanDown ^ 2) 3 q11EdgeS005G018082F02AtanP3 q11EdgeS005G018082F02AtanP4 q11EdgeS005G018082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b981c9653df99927 : q11EdgeS005G018082F02AtanP5 = N3.frac (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanP5_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP5 = N3.frac (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b981c9653df99927
  have hBridge2 : q11EdgeS005G018082F02AtanP4 = N3.frac (36233951500185247258917149319711036131411621183201367462163212091001800326507522721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d00f42c91cc9306a
  have hBridge3 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge10 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36233951500185247258917149319711036131411621183201367462163212091001800326507522721 : Int) * (436293682690535659081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F02AtanP4 * (q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F02AtanP4 * (q11EdgeS005G018082F02AtanDown ^ 2)) = q11EdgeS005G018082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02AtanDown ^ 2) 4 q11EdgeS005G018082F02AtanP4 q11EdgeS005G018082F02AtanP5 q11EdgeS005G018082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3cfac75c568e89c1 : q11EdgeS005G018082F02AtanP6 = N3.frac (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanP6_exact : (q11EdgeS005G018082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G018082F02AtanP6 = N3.frac (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3cfac75c568e89c1
  have hBridge2 : q11EdgeS005G018082F02AtanP5 = N3.frac (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b981c9653df99927
  have hBridge3 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20887644259 : Int) * (20887644259 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436293682690535659081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F02AtanDown ^ 2) = (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanDown) := pow_two q11EdgeS005G018082F02AtanDown
  have hBridge10 : (q11EdgeS005G018082F02AtanDown ^ 2) = N3.frac (436293682690535659081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15808644138446080788962778819169825489668963183081849518146840814155436524332685626666181919050317479401 : Int) * (436293682690535659081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F02AtanP5 * (q11EdgeS005G018082F02AtanDown ^ 2)) = N3.frac (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F02AtanP5 * (q11EdgeS005G018082F02AtanDown ^ 2)) = q11EdgeS005G018082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F02AtanDown ^ 2) 5 q11EdgeS005G018082F02AtanP5 q11EdgeS005G018082F02AtanP6 q11EdgeS005G018082F02AtanP5_exact hBridge19
def q11EdgeS005G018082F02AtanSeries : QI := ⟨((174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941 : Rat) / (45045 * 2 ^ 494)), ((174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G018082F02AtanShifted : QI := ⟨((70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G018082F02AtanPositive : QI := ⟨((274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G018082F02AtanValue : QI := ⟨((1374361620939 : Rat) / 1099511627776), ((1374361620941 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dd3639c46bc1a6d1 : q11EdgeS005G018082F02AtanSeries.lo = N3.frac (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01893a3e885a1365 : q11EdgeS005G018082F02AtanSeries.hi = N3.frac (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanSeries_exact : atser q11EdgeS005G018082F02AtanRatio = q11EdgeS005G018082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082F02AtanRatio q11EdgeS005G018082F02AtanDown q11EdgeS005G018082F02AtanUp q11EdgeS005G018082F02AtanH0 q11EdgeS005G018082F02AtanP6 q11EdgeS005G018082F02AtanSeries
    q11EdgeS005G018082F02AtanDown_exact q11EdgeS005G018082F02AtanUp_exact q11EdgeS005G018082F02AtanH0_exact q11EdgeS005G018082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F02AtanDown = N3.frac (20887644259) (274877906944) := by simp only [q11EdgeS005G018082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F02AtanUp = N3.frac (83550577037) (1099511627776) := by simp only [q11EdgeS005G018082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F02AtanH0 = N3.frac (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d5d295685a269914
  have hBridge7 : q11EdgeS005G018082F02AtanP6 = N3.frac (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3cfac75c568e89c1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (20887644259 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20887644259 : Int) * (8516629610850673670687897595255199937830429047987229984020727678783990974482099231456795314278454395082475369156727373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (177892329597114478003826520786312182621320918219697299881043214236754825179248835510206842852826458672837784476075422183871601607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanH0) = N3.frac (177892329597114478003826520786312182621320918219697299881043214236754825179248835510206842852826458672837784476075422183871601607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20887644259 : Int) * (6897211569506790845204887540755000288457787270045531281781559621257744112859204999715996857264996396602077814722464176090481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) = N3.frac (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) / (13 : Rat)) = N3.frac (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((177892329597114478003826520786312182621320918219697299881043214236754825179248835510206842852826458672837784476075422183871601607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanH0) - ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) / (13 : Rat))) = N3.frac (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((177892329597114478003826520786312182621320918219697299881043214236754825179248835510206842852826458672837784476075422183871601607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (144066501642916899259357626919391810300748644235009824146509505115030533178254621387621938386113244425141077774158944526049500524198579 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (174735137168595242258976363892070523163192872621541569385194043659070153478373465644949283488813585481801731420317031023197780684515382269613537086046411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanH0) + ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) / (13 : Rat))) = N3.frac (174735137168595242258976363892070523163192872621541569385194043659070153478373465644949283488813585481801731420317031023197780684515382269613537086046411) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((83550577037 : Int) * 274877906944 - (20887644259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082F02AtanUp - q11EdgeS005G018082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((174735137168595242258976363892070523163192872621541569385194043659070153478373465644949283488813585481801731420317031023197780684515382269613537086046411 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanH0) + ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F02AtanUp - q11EdgeS005G018082F02AtanDown)) = N3.frac (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082F02AtanSeries.lo = N3.frac (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd3639c46bc1a6d1
  have hBridge52 : q11EdgeS005G018082F02AtanSeries.hi = N3.frac (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01893a3e885a1365
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanH0) - ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) / (13 : Rat))) = q11EdgeS005G018082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanH0) + ((q11EdgeS005G018082F02AtanDown * q11EdgeS005G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F02AtanUp - q11EdgeS005G018082F02AtanDown)) = q11EdgeS005G018082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d5cfc1ac1049e6a0 : q11EdgeS005G018082F02AtanShifted.lo = N3.frac (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14c1fef09869bab8 : q11EdgeS005G018082F02AtanShifted.hi = N3.frac (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanShifted_exact : atanS q11EdgeS005G018082F02AtanReduced = q11EdgeS005G018082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082F02AtanReduced q11EdgeS005G018082F02AtanRatio q11EdgeS005G018082F02AtanIndex q11EdgeS005G018082F02AtanSeries q11EdgeS005G018082F02AtanShifted
    q11EdgeS005G018082F02AtanIndex_exact q11EdgeS005G018082F02AtanRatio_exact q11EdgeS005G018082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F02AtanSeries.lo = N3.frac (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd3639c46bc1a6d1
  have hBridge9 : q11EdgeS005G018082F02AtanSeries.hi = N3.frac (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01893a3e885a1365
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (174735137168594243878119978477958655814838321236296185197089495040988818167503018483354358184287369261768715655533164795528805763029816746574904389893941 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G018082F02AtanSeries.lo) = N3.frac (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (174735137170690631080473683084697357782477043133538994991092299148694455943787347035865636094012195138083426128200842081486053323556410501956637705535691 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G018082F02AtanSeries.hi) = N3.frac (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082F02AtanShifted.lo = N3.frac (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5cfc1ac1049e6a0
  have hBridge21 : q11EdgeS005G018082F02AtanShifted.hi = N3.frac (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14c1fef09869bab8
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G018082F02AtanSeries.lo) = q11EdgeS005G018082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G018082F02AtanSeries.hi) = q11EdgeS005G018082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3258c16dff0d2136 : q11EdgeS005G018082F02AtanPositive.lo = N3.frac (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5d6ecb59f1c7175 : q11EdgeS005G018082F02AtanPositive.hi = N3.frac (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F02AtanPositive_exact : atanP q11EdgeS005G018082F02AtanMagnitude = q11EdgeS005G018082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082F02AtanMagnitude q11EdgeS005G018082F02AtanReduced q11EdgeS005G018082F02AtanShifted q11EdgeS005G018082F02AtanPositive
    q11EdgeS005G018082F02AtanReduced_exact q11EdgeS005G018082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F02AtanMagnitude = N3.frac (59120835212027887818109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 19645948597950000000000 < (59120835212027887818109 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G018082F02AtanShifted.lo = N3.frac (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5cfc1ac1049e6a0
  have hBridge24 : q11EdgeS005G018082F02AtanShifted.hi = N3.frac (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14c1fef09869bab8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (70490126673950553150806529778842203891532899923093556063192141025937464975930341825272711939309441976900943036345880320397072029857750914479756242376157556101988374747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F02AtanShifted.hi) = N3.frac (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (70490126673750626087154346879878751988966993784061403418737636856680210785832969968832849568907096935367271310255609962342751180011814188234991743243389021888424027941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F02AtanShifted.lo) = N3.frac (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082F02AtanPositive.lo = N3.frac (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3258c16dff0d2136
  have hBridge46 : q11EdgeS005G018082F02AtanPositive.hi = N3.frac (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c5d6ecb59f1c7175
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F02AtanShifted.hi) = q11EdgeS005G018082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F02AtanShifted.lo) = q11EdgeS005G018082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082F02AtanValue_exact : atanI q11EdgeS005G018082F02AtanArgument = q11EdgeS005G018082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082F02AtanArgument q11EdgeS005G018082F02AtanMagnitude q11EdgeS005G018082F02AtanPositive q11EdgeS005G018082F02AtanValue
    q11EdgeS005G018082F02AtanMagnitude_exact q11EdgeS005G018082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F02AtanArgument = N3.frac (59120835212027887818109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 19645948597950000000000 ≤ (59120835212027887818109 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F02AtanPositive.lo = N3.frac (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3258c16dff0d2136
  have hBridge10 : q11EdgeS005G018082F02AtanPositive.hi = N3.frac (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c5d6ecb59f1c7175
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1374361620939 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 135513608550777167764788167017386911926365654863255318301390527692749152440696401761554089372732942029891624910265723593032338912869133484445890452917645503177601056768 rfl
  have hInt13 : (274641225548916711149375464478509529210810075424126247238615833650442352065596417629463490236604120670898859177529370114630843439844315498194190555152928082175019558693 : Int) * 1099511627776 < ((1374361620939 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84203834338260129207999406757664925952455600349781596527438730504633456895454133173319642521790488971505881515302653482476183062870774033713236075082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G018082F02AtanPositive.lo) = N3.frac (1374361620939) 1099511627776 := root129_rdn_cert (1374361620939 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1374361620941 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 135618298062336869935504710465082596183582600580309328964752160344640063383203651430498445282580093617891217985520986465825913951425427508062701805981535917718963748863 rfl
  have hInt17 : (274641225549116638214126234591918167598239919432033659072464444095764790829837935776890265653687218387106899563092257627692151821818094109816497664164396153979379538139 : Int) * 1099511627776 ≤ (1374361620941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84099144826700427037282863309969241695238654632727585864077097852742545952946883504375286611943337383506288440047390609682608024314480010096424722018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G018082F02AtanPositive.hi) = N3.frac (1374361620941) 1099511627776 := root129_rup_cert (1374361620941 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082F02AtanValue.lo = N3.frac (1374361620939) (1099511627776) := by simp only [q11EdgeS005G018082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082F02AtanValue.hi = N3.frac (1374361620941) (1099511627776) := by simp only [q11EdgeS005G018082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1374361620939 : Int) * 1099511627776 = (1374361620939 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082F02AtanPositive.lo) = q11EdgeS005G018082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1374361620941 : Int) * 1099511627776 = (1374361620941 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082F02AtanPositive.hi) = q11EdgeS005G018082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082F02 : EV := ⟨⟨((1864736686521 : Rat) / 1099511627776), ((932368343265 : Rat) / 549755813888)⟩, ⟨((2529593500439 : Rat) / 2199023255552), ((2529593500443 : Rat) / 2199023255552)⟩, ⟨((1374361620939 : Rat) / 1099511627776), ((1374361620941 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G018082F02AtU_exact : edge q11EdgeS005G018082F02U q11EdgeS005G018082Y = q11EdgeS005G018082F02 := by
  refine q11Edge082_exact q11EdgeS005G018082F02U q11EdgeS005G018082Y q11EdgeS005G018082F02LogArgument q11EdgeS005G018082F02AtanArgument q11EdgeS005G018082F02LogValue q11EdgeS005G018082F02AtanValue q11EdgeS005G018082F02
    q11EdgeS005G018082F02LogArgument_exact q11EdgeS005G018082F02AtanArgument_exact q11EdgeS005G018082F02LogValue_exact q11EdgeS005G018082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F02U = N3.frac (59120835212027887818109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (59120835212027887818109 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082F02LogValue.lo = N3.frac (2529593500439) (1099511627776) := by simp only [q11EdgeS005G018082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082F02LogValue.hi = N3.frac (2529593500443) (1099511627776) := by simp only [q11EdgeS005G018082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2529593500439 : Int) * (2199023255552 : Int) = (2529593500439 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) = N3.frac (2529593500439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2529593500443 : Int) * (2199023255552 : Int) = (2529593500443 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) = N3.frac (2529593500443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082F02AtanValue.lo = N3.frac (1374361620939) (1099511627776) := by simp only [q11EdgeS005G018082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082F02AtanValue.hi = N3.frac (1374361620941) (1099511627776) := by simp only [q11EdgeS005G018082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2529593500439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (330570244887 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) - (1 : Rat)) = N3.frac (330570244887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59120835212027887818109 : Int) * (330570244887 : Int) * (43364531978545266004592856924160000 : Int) = (19543588973964031443905656243258683 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) - (1 : Rat))) = N3.frac (19543588973964031443905656243258683) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (1374361620939 : Int) * (33878540608238489066088169472 : Int) = (42188496499941931894492265625 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.lo) = N3.frac (42188496499941931894492265625) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((19543588973964031443905656243258683 : Int) * 33878540608238489066088169472 + (42188496499941931894492265625 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (73544864493889704268855756243258683 : Int) * 43364531978545266004592856924160000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.lo)) = N3.frac (73544864493889704268855756243258683) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2529593500443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (330570244891 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) - (1 : Rat)) = N3.frac (330570244891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (59120835212027887818109 : Int) * (330570244891 : Int) * (43364531978545266004592856924160000 : Int) = (19543588974200514784753767794531119 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) - (1 : Rat))) = N3.frac (19543588974200514784753767794531119) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (1374361620941 : Int) * (33878540608238489066088169472 : Int) = (42188496500003325483860859375 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.hi) = N3.frac (42188496500003325483860859375) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((19543588974200514784753767794531119 : Int) * 33878540608238489066088169472 + (42188496500003325483860859375 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (73544864494204771404095667794531119 : Int) * 43364531978545266004592856924160000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.hi)) = N3.frac (73544864494204771404095667794531119) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt79 : (1864736686521 : Int) * 43364531978545266004592856924160000 ≤ (73544864493889704268855756243258683 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (73544864493889704268855756243258683 : Int) * 1099511627776 < ((1864736686521 : Int)+1) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.lo))) = N3.frac (1864736686521) 1099511627776 := root129_rdn_cert (1864736686521 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((1864736686530 : Int)-1) * 43364531978545266004592856924160000 < (73544864494204771404095667794531119 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (73544864494204771404095667794531119 : Int) * 1099511627776 ≤ (1864736686530 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.hi))) = N3.frac (1864736686530) 1099511627776 := root129_rup_cert (1864736686530 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082F02.g.lo = N3.frac (1864736686521) (1099511627776) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1864736686521 : Int) * 1099511627776 = (1864736686521 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.lo))) = q11EdgeS005G018082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082F02.g.hi = N3.frac (932368343265) (549755813888) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1864736686530 : Int) * 549755813888 = (932368343265 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F02AtanValue.hi))) = q11EdgeS005G018082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082F02.l.lo = N3.frac (2529593500439) (2199023255552) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2529593500439 : Int) * 2199023255552 = (2529593500439 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.lo) = q11EdgeS005G018082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082F02.l.hi = N3.frac (2529593500443) (2199023255552) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2529593500443 : Int) * 2199023255552 = (2529593500443 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F02LogValue.hi) = q11EdgeS005G018082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082F02.a.lo = N3.frac (1374361620939) (1099511627776) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1374361620939 : Int) * 1099511627776 = (1374361620939 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082F02AtanValue.lo = q11EdgeS005G018082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082F02.a.hi = N3.frac (1374361620941) (1099511627776) := by simp only [q11EdgeS005G018082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1374361620941 : Int) * 1099511627776 = (1374361620941 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082F02AtanValue.hi = q11EdgeS005G018082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082F02_exact : edge (q11EdgeS005G018082X + frequencyEdge 2) q11EdgeS005G018082Y = q11EdgeS005G018082F02 := by
  rw [q11EdgeS005G018082F02U_exact]
  exact q11EdgeS005G018082F02AtU_exact

end Li2Lean.P0.Q11Data
end
