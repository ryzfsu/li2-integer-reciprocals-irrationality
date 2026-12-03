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

def q11EdgeS005G018082P01U : Rat := ((1213052673981392739367 : Rat) / 9859953019837409102500)
def q11EdgeS005G018082P01LogArgument : Rat := ((97962320868176799787517620064864264391560689 : Rat) / 97218673553400843178367164899949855506250000)
def q11EdgeS005G018082P01AtanArgument : Rat := ((1213052673981392739367 : Rat) / 9822974298975000000000)
theorem q11EdgeS005G018082P01U_exact : q11EdgeS005G018082X - pinnedEdge 1 = q11EdgeS005G018082P01U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (12 : Int) * 19719906039674818205000) * (9859953019837409102500 : Int) = (1213052673981392739367 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 1) = N3.frac (1213052673981392739367) (9859953019837409102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P01U = N3.frac (1213052673981392739367) (9859953019837409102500) := by simp only [q11EdgeS005G018082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1213052673981392739367 : Int) * 9859953019837409102500 = (1213052673981392739367 : Int) * 9859953019837409102500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 1) = q11EdgeS005G018082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P01LogArgument_exact : q11EdgeS005G018082P01U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P01LogArgument := by
  have hBridge1 : q11EdgeS005G018082P01U = N3.frac (1213052673981392739367) (9859953019837409102500) := by simp only [q11EdgeS005G018082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1213052673981392739367 : Int) * (1213052673981392739367 : Int) * (97218673553400843178367164899949855506250000 : Int) = (1471496789853407101466995064864264391560689 : Int) * 9859953019837409102500 * 9859953019837409102500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01U * q11EdgeS005G018082P01U) = N3.frac (1471496789853407101466995064864264391560689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01U ^ 2) = (q11EdgeS005G018082P01U * q11EdgeS005G018082P01U) := pow_two q11EdgeS005G018082P01U
  have hBridge8 : (q11EdgeS005G018082P01U ^ 2) = N3.frac (1471496789853407101466995064864264391560689) (97218673553400843178367164899949855506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1471496789853407101466995064864264391560689 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 97218673553400843178367164899949855506250000) * (97218673553400843178367164899949855506250000 : Int) = (97962320868176799787517620064864264391560689 : Int) * 97218673553400843178367164899949855506250000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P01U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P01LogArgument = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97962320868176799787517620064864264391560689 : Int) * 97218673553400843178367164899949855506250000 = (97962320868176799787517620064864264391560689 : Int) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P01U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P01AtanArgument_exact : q11EdgeS005G018082P01U / q11EdgeS005G018082Y = q11EdgeS005G018082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P01U = N3.frac (1213052673981392739367) (9859953019837409102500) := by simp only [q11EdgeS005G018082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1213052673981392739367 : Int) * 3943981207934963641 * (9822974298975000000000 : Int) = (1213052673981392739367 : Int) * 9859953019837409102500 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01U / q11EdgeS005G018082Y) = N3.frac (1213052673981392739367) (9822974298975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P01AtanArgument = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1213052673981392739367 : Int) * 9822974298975000000000 = (1213052673981392739367 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P01U / q11EdgeS005G018082Y) = q11EdgeS005G018082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P01LogK : Int := 0
def q11EdgeS005G018082P01LogDown : Rat := ((1107922037419 : Rat) / 1099511627776)
def q11EdgeS005G018082P01LogUp : Rat := ((276980509355 : Rat) / 274877906944)
def q11EdgeS005G018082P01LogY : Rat := ((8410409643 : Rat) / 2207433665195)
theorem q11EdgeS005G018082P01LogK_exact : logRed q11EdgeS005G018082P01LogArgument = q11EdgeS005G018082P01LogK := by
  have hBridge1 : q11EdgeS005G018082P01LogArgument = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (97218673553400843178367164899949855506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (39526466953391644816601952678795186629044209 : Int) * 97962320868176799787517620064864264391560689 + (-39828813713927569133465761181421147083595662 : Int) * 97218673553400843178367164899949855506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P01LogArgument.num = (97962320868176799787517620064864264391560689 : Int) ∧ q11EdgeS005G018082P01LogArgument.den = (97218673553400843178367164899949855506250000 : Nat) := N3.canonical hInt2 (39526466953391644816601952678795186629044209) (-39828813713927569133465761181421147083595662) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 97962320868176799787517620064864264391560689 := by decide +kernel
  have hInt6 : (97962320868176799787517620064864264391560689 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 97962320868176799787517620064864264391560689 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 97218673553400843178367164899949855506250000 := by decide +kernel
  have hInt9 : (97218673553400843178367164899949855506250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 97218673553400843178367164899949855506250000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (97962320868176799787517620064864264391560689 : Int) * 1 * (97218673553400843178367164899949855506250000 : Int) = (97962320868176799787517620064864264391560689 : Int) * 97218673553400843178367164899949855506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P01LogArgument / pow2z (0 : Int)) = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97218673553400843178367164899949855506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (97962320868176799787517620064864264391560689 : Int) * 3 ≤ (4 : Int) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (97218673553400843178367164899949855506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 97218673553400843178367164899949855506250000 ≤ (97962320868176799787517620064864264391560689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 97962320868176799787517620064864264391560689 : Int) - (Nat.log2 97218673553400843178367164899949855506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P01LogDown_exact : rdn (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK) = q11EdgeS005G018082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogArgument = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (97962320868176799787517620064864264391560689 : Int) * 1 * (97218673553400843178367164899949855506250000 : Int) = (97962320868176799787517620064864264391560689 : Int) * 97218673553400843178367164899949855506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK) = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97218673553400843178367164899949855506250000 : Nat) := by decide +kernel
  have hInt17 : (1107922037419 : Int) * 97218673553400843178367164899949855506250000 ≤ (97962320868176799787517620064864264391560689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (97962320868176799787517620064864264391560689 : Int) * 1099511627776 < ((1107922037419 : Int)+1) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK)) = N3.frac (1107922037419) 1099511627776 := root129_rdn_cert (1107922037419 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P01LogDown = N3.frac (1107922037419) (1099511627776) := by simp only [q11EdgeS005G018082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1107922037419 : Int) * 1099511627776 = (1107922037419 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK)) = q11EdgeS005G018082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P01LogUp_exact : rup (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK) = q11EdgeS005G018082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogArgument = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (97962320868176799787517620064864264391560689 : Int) * 1 * (97218673553400843178367164899949855506250000 : Int) = (97962320868176799787517620064864264391560689 : Int) * 97218673553400843178367164899949855506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK) = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97218673553400843178367164899949855506250000 : Nat) := by decide +kernel
  have hInt17 : ((1107922037420 : Int)-1) * 97218673553400843178367164899949855506250000 < (97962320868176799787517620064864264391560689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (97962320868176799787517620064864264391560689 : Int) * 1099511627776 ≤ (1107922037420 : Int) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK)) = N3.frac (1107922037420) 1099511627776 := root129_rup_cert (1107922037420 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P01LogUp = N3.frac (276980509355) (274877906944) := by simp only [q11EdgeS005G018082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1107922037420 : Int) * 274877906944 = (276980509355 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P01LogArgument / pow2z q11EdgeS005G018082P01LogK)) = q11EdgeS005G018082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P01LogY_exact : logCoordinate q11EdgeS005G018082P01LogDown = q11EdgeS005G018082P01LogY := by
  have hBridge1 : q11EdgeS005G018082P01LogDown = N3.frac (1107922037419) (1099511627776) := by simp only [q11EdgeS005G018082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1107922037419 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (8410409643 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P01LogDown - (1 : Rat)) = N3.frac (8410409643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1107922037419 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2207433665195 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P01LogDown + (1 : Rat)) = N3.frac (2207433665195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8410409643 : Int) * 1099511627776 * (2207433665195 : Int) = (8410409643 : Int) * 1099511627776 * (2207433665195 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P01LogDown - (1 : Rat)) / (q11EdgeS005G018082P01LogDown + (1 : Rat))) = N3.frac (8410409643) (2207433665195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P01LogDown = ((q11EdgeS005G018082P01LogDown - (1 : Rat)) / (q11EdgeS005G018082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P01LogDown = N3.frac (8410409643) (2207433665195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8410409643 : Int) * 2207433665195 = (8410409643 : Int) * 2207433665195 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P01LogDown = q11EdgeS005G018082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P01LogH0 : Rat := ((211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068 : Rat) / 211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125)
def q11EdgeS005G018082P01LogH1 : Rat := ((43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621 : Rat) / 130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375)
def q11EdgeS005G018082P01LogH2 : Rat := ((1781768159288251895102855108097989633770634355503972325799576330451105356768 : Rat) / 8908748421848219540779250948879402566350215583862475360815361195325368703125)
def q11EdgeS005G018082P01LogH3 : Rat := ((261185002120721168463960523174170875417120875296007 : Rat) / 1828274372404817566816519437620600150698514281848125)
def q11EdgeS005G018082P01LogH4 : Rat := ((53601033863511812504755316 : Rat) / 482403575237386904084414475)
def q11EdgeS005G018082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P01LogP1 : Rat := ((70734990363067387449 : Rat) / 4872763386236231354388025)
def q11EdgeS005G018082P01LogP2 : Rat := ((5003438861663236172880208849042282727601 : Rat) / 23743823018244383984630122566501300658422263400625)
def q11EdgeS005G018082P01LogP3 : Rat := ((353918199661945869821189524273208110773302274635312793279849 : Rat) / 115698031452574279750379882452979254108444358231980199491108586952277515625)
def q11EdgeS005G018082P01LogP4 : Rat := ((25034400442401900604259384727205266342829267947645952029734301311551380367215201 : Rat) / 563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625)
def q11EdgeS005G018082P01LogP5 : Rat := ((1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249 : Rat) / 2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625)
def q11EdgeS005G018082P01LogP6 : Rat := ((125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801 : Rat) / 13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625)
theorem q11EdgeS005G018082P01LogH6_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 6 0 = q11EdgeS005G018082P01LogH6 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P01LogH5_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 5 1 = q11EdgeS005G018082P01LogH5 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70734990363067387449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4872763386236231354388025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH6)) = q11EdgeS005G018082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 5 0 q11EdgeS005G018082P01LogH6 q11EdgeS005G018082P01LogH5 q11EdgeS005G018082P01LogH6_exact hBridge32
theorem q11EdgeS005G018082P01LogH4_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 4 2 = q11EdgeS005G018082P01LogH4 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH4 = N3.frac (53601033863511812504755316) (482403575237386904084414475) := by simp only [q11EdgeS005G018082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53600397248598544898268275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70734990363067387449 : Int) * (1 : Int) * (53600397248598544898268275 : Int) = (70734990363067387449 : Int) * 4872763386236231354388025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH5) = N3.frac (70734990363067387449) (53600397248598544898268275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53600397248598544898268275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (482403575237386904084414475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53600397248598544898268275 + (70734990363067387449 : Int) * 9) * (482403575237386904084414475 : Int) = (53601033863511812504755316 : Int) * 9 * 53600397248598544898268275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH5)) = N3.frac (53601033863511812504755316) (482403575237386904084414475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482403575237386904084414475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (482403575237386904084414475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53601033863511812504755316 : Int) * 482403575237386904084414475 = (53601033863511812504755316 : Int) * 482403575237386904084414475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH5)) = q11EdgeS005G018082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 4 1 q11EdgeS005G018082P01LogH5 q11EdgeS005G018082P01LogH4 q11EdgeS005G018082P01LogH5_exact hBridge32
theorem q11EdgeS005G018082P01LogH3_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 3 3 = q11EdgeS005G018082P01LogH3 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH3 = N3.frac (261185002120721168463960523174170875417120875296007) (1828274372404817566816519437620600150698514281848125) := by simp only [q11EdgeS005G018082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P01LogH4 = N3.frac (53601033863511812504755316) (482403575237386904084414475) := by simp only [q11EdgeS005G018082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (482403575237386904084414475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (261182053200688223830931348231514307242644897406875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70734990363067387449 : Int) * (53601033863511812504755316 : Int) * (261182053200688223830931348231514307242644897406875 : Int) = (421274290420661861310706093795453496568269876 : Int) * 4872763386236231354388025 * 482403575237386904084414475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH4) = N3.frac (421274290420661861310706093795453496568269876) (261182053200688223830931348231514307242644897406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (261182053200688223830931348231514307242644897406875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1828274372404817566816519437620600150698514281848125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 261182053200688223830931348231514307242644897406875 + (421274290420661861310706093795453496568269876 : Int) * 7) * (1828274372404817566816519437620600150698514281848125 : Int) = (261185002120721168463960523174170875417120875296007 : Int) * 7 * 261182053200688223830931348231514307242644897406875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH4)) = N3.frac (261185002120721168463960523174170875417120875296007) (1828274372404817566816519437620600150698514281848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1828274372404817566816519437620600150698514281848125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1828274372404817566816519437620600150698514281848125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (261185002120721168463960523174170875417120875296007 : Int) * 1828274372404817566816519437620600150698514281848125 = (261185002120721168463960523174170875417120875296007 : Int) * 1828274372404817566816519437620600150698514281848125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH4)) = q11EdgeS005G018082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 3 2 q11EdgeS005G018082P01LogH4 q11EdgeS005G018082P01LogH3 q11EdgeS005G018082P01LogH4_exact hBridge32
theorem q11EdgeS005G018082P01LogH2_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 2 4 = q11EdgeS005G018082P01LogH2 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH2 = N3.frac (1781768159288251895102855108097989633770634355503972325799576330451105356768) (8908748421848219540779250948879402566350215583862475360815361195325368703125) := by simp only [q11EdgeS005G018082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P01LogH3 = N3.frac (261185002120721168463960523174170875417120875296007) (1828274372404817566816519437620600150698514281848125) := by simp only [q11EdgeS005G018082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1828274372404817566816519437620600150698514281848125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70734990363067387449 : Int) * (261185002120721168463960523174170875417120875296007 : Int) * (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) = (18474918607986947004918322109120500591238731477253636504091386031616143 : Int) * 4872763386236231354388025 * 1828274372404817566816519437620600150698514281848125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH3) = N3.frac (18474918607986947004918322109120500591238731477253636504091386031616143) (8908748421848219540779250948879402566350215583862475360815361195325368703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8908748421848219540779250948879402566350215583862475360815361195325368703125 + (18474918607986947004918322109120500591238731477253636504091386031616143 : Int) * 5) * (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) = (1781768159288251895102855108097989633770634355503972325799576330451105356768 : Int) * 5 * 8908748421848219540779250948879402566350215583862475360815361195325368703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH3)) = N3.frac (1781768159288251895102855108097989633770634355503972325799576330451105356768) (8908748421848219540779250948879402566350215583862475360815361195325368703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1781768159288251895102855108097989633770634355503972325799576330451105356768 : Int) * 8908748421848219540779250948879402566350215583862475360815361195325368703125 = (1781768159288251895102855108097989633770634355503972325799576330451105356768 : Int) * 8908748421848219540779250948879402566350215583862475360815361195325368703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH3)) = q11EdgeS005G018082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 2 3 q11EdgeS005G018082P01LogH3 q11EdgeS005G018082P01LogH2 q11EdgeS005G018082P01LogH3_exact hBridge32
theorem q11EdgeS005G018082P01LogH1_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 1 5 = q11EdgeS005G018082P01LogH1 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH1 = N3.frac (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621) (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375) := by simp only [q11EdgeS005G018082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P01LogH2 = N3.frac (1781768159288251895102855108097989633770634355503972325799576330451105356768) (8908748421848219540779250948879402566350215583862475360815361195325368703125) := by simp only [q11EdgeS005G018082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8908748421848219540779250948879402566350215583862475360815361195325368703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43410223127171812333194253123200506608936201050650598843884006645151939294588954628354568972280078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70734990363067387449 : Int) * (1781768159288251895102855108097989633770634355503972325799576330451105356768 : Int) * (43410223127171812333194253123200506608936201050650598843884006645151939294588954628354568972280078125 : Int) = (126033353576474815550180803915977017002791063252418445773980899808344071187872037836006830404832 : Int) * 4872763386236231354388025 * 8908748421848219540779250948879402566350215583862475360815361195325368703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH2) = N3.frac (126033353576474815550180803915977017002791063252418445773980899808344071187872037836006830404832) (43410223127171812333194253123200506608936201050650598843884006645151939294588954628354568972280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43410223127171812333194253123200506608936201050650598843884006645151939294588954628354568972280078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43410223127171812333194253123200506608936201050650598843884006645151939294588954628354568972280078125 + (126033353576474815550180803915977017002791063252418445773980899808344071187872037836006830404832 : Int) * 3) * (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 : Int) = (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621 : Int) * 3 * 43410223127171812333194253123200506608936201050650598843884006645151939294588954628354568972280078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH2)) = N3.frac (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621) (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621 : Int) * 130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 = (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621 : Int) * 130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH2)) = q11EdgeS005G018082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 1 4 q11EdgeS005G018082P01LogH2 q11EdgeS005G018082P01LogH1 q11EdgeS005G018082P01LogH2_exact hBridge32
theorem q11EdgeS005G018082P01LogH0_exact : hsum (q11EdgeS005G018082P01LogY ^ 2) 0 6 = q11EdgeS005G018082P01LogH0 := by
  have hBridge1 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge8 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P01LogH0 = N3.frac (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068) (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125) := by simp only [q11EdgeS005G018082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P01LogH1 = N3.frac (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621) (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375) := by simp only [q11EdgeS005G018082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70734990363067387449 : Int) * (43410601227232541757640903665612254539987209423840356099221328587851364326802518244468076992771292621 : Int) * (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) = (1023549486487751714687661290906842532045592871865066259221536770282166923584234728819911309392030022093322153424387237943 : Int) * 4872763386236231354388025 * 130230669381515436999582759369601519826808603151951796531652019935455817883766863885063706916840234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH1) = N3.frac (1023549486487751714687661290906842532045592871865066259221536770282166923584234728819911309392030022093322153424387237943) (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 + (1023549486487751714687661290906842532045592871865066259221536770282166923584234728819911309392030022093322153424387237943 : Int) * 1) * (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) = (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068 : Int) * 1 * 211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH1)) = N3.frac (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068) (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068 : Int) * 211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 = (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068 : Int) * 211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P01LogY ^ 2) * q11EdgeS005G018082P01LogH1)) = q11EdgeS005G018082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 0 5 q11EdgeS005G018082P01LogH1 q11EdgeS005G018082P01LogH0 q11EdgeS005G018082P01LogH1_exact hBridge32
theorem q11EdgeS005G018082P01LogP0_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P01LogP0 := by
  have hBridge1 : q11EdgeS005G018082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P01LogP1_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P01LogP1 := by
  have hBridge1 : q11EdgeS005G018082P01LogP1 = N3.frac (70734990363067387449) (4872763386236231354388025) := by simp only [q11EdgeS005G018082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge10 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (70734990363067387449 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 1 * 4872763386236231354388025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogP0 * (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70734990363067387449 : Int) * 4872763386236231354388025 = (70734990363067387449 : Int) * 4872763386236231354388025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P01LogP0 * (q11EdgeS005G018082P01LogY ^ 2)) = q11EdgeS005G018082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 0 q11EdgeS005G018082P01LogP0 q11EdgeS005G018082P01LogP1 q11EdgeS005G018082P01LogP0_exact hBridge19
theorem q11EdgeS005G018082P01LogP2_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P01LogP2 := by
  have hBridge1 : q11EdgeS005G018082P01LogP2 = N3.frac (5003438861663236172880208849042282727601) (23743823018244383984630122566501300658422263400625) := by simp only [q11EdgeS005G018082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P01LogP1 = N3.frac (70734990363067387449) (4872763386236231354388025) := by simp only [q11EdgeS005G018082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge10 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge9.trans hBridge8
  have hInt11 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23743823018244383984630122566501300658422263400625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70734990363067387449 : Int) * (70734990363067387449 : Int) * (23743823018244383984630122566501300658422263400625 : Int) = (5003438861663236172880208849042282727601 : Int) * 4872763386236231354388025 * 4872763386236231354388025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogP1 * (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (5003438861663236172880208849042282727601) (23743823018244383984630122566501300658422263400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23743823018244383984630122566501300658422263400625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23743823018244383984630122566501300658422263400625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5003438861663236172880208849042282727601 : Int) * 23743823018244383984630122566501300658422263400625 = (5003438861663236172880208849042282727601 : Int) * 23743823018244383984630122566501300658422263400625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P01LogP1 * (q11EdgeS005G018082P01LogY ^ 2)) = q11EdgeS005G018082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 1 q11EdgeS005G018082P01LogP1 q11EdgeS005G018082P01LogP2 q11EdgeS005G018082P01LogP1_exact hBridge19
theorem q11EdgeS005G018082P01LogP3_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P01LogP3 := by
  have hBridge1 : q11EdgeS005G018082P01LogP3 = N3.frac (353918199661945869821189524273208110773302274635312793279849) (115698031452574279750379882452979254108444358231980199491108586952277515625) := by simp only [q11EdgeS005G018082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P01LogP2 = N3.frac (5003438861663236172880208849042282727601) (23743823018244383984630122566501300658422263400625) := by simp only [q11EdgeS005G018082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge10 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge9.trans hBridge8
  have hInt11 : (23743823018244383984630122566501300658422263400625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (115698031452574279750379882452979254108444358231980199491108586952277515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5003438861663236172880208849042282727601 : Int) * (70734990363067387449 : Int) * (115698031452574279750379882452979254108444358231980199491108586952277515625 : Int) = (353918199661945869821189524273208110773302274635312793279849 : Int) * 23743823018244383984630122566501300658422263400625 * 4872763386236231354388025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogP2 * (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (353918199661945869821189524273208110773302274635312793279849) (115698031452574279750379882452979254108444358231980199491108586952277515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115698031452574279750379882452979254108444358231980199491108586952277515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (115698031452574279750379882452979254108444358231980199491108586952277515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (353918199661945869821189524273208110773302274635312793279849 : Int) * 115698031452574279750379882452979254108444358231980199491108586952277515625 = (353918199661945869821189524273208110773302274635312793279849 : Int) * 115698031452574279750379882452979254108444358231980199491108586952277515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P01LogP2 * (q11EdgeS005G018082P01LogY ^ 2)) = q11EdgeS005G018082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 2 q11EdgeS005G018082P01LogP2 q11EdgeS005G018082P01LogP3 q11EdgeS005G018082P01LogP2_exact hBridge19
theorem q11EdgeS005G018082P01LogP4_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P01LogP4 := by
  have hBridge1 : q11EdgeS005G018082P01LogP4 = N3.frac (25034400442401900604259384727205266342829267947645952029734301311551380367215201) (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625) := by simp only [q11EdgeS005G018082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P01LogP3 = N3.frac (353918199661945869821189524273208110773302274635312793279849) (115698031452574279750379882452979254108444358231980199491108586952277515625) := by simp only [q11EdgeS005G018082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge10 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge9.trans hBridge8
  have hInt11 : (115698031452574279750379882452979254108444358231980199491108586952277515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (353918199661945869821189524273208110773302274635312793279849 : Int) * (70734990363067387449 : Int) * (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 : Int) = (25034400442401900604259384727205266342829267947645952029734301311551380367215201 : Int) * 115698031452574279750379882452979254108444358231980199491108586952277515625 * 4872763386236231354388025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogP3 * (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (25034400442401900604259384727205266342829267947645952029734301311551380367215201) (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25034400442401900604259384727205266342829267947645952029734301311551380367215201 : Int) * 563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 = (25034400442401900604259384727205266342829267947645952029734301311551380367215201 : Int) * 563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P01LogP3 * (q11EdgeS005G018082P01LogY ^ 2)) = q11EdgeS005G018082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 3 q11EdgeS005G018082P01LogP3 q11EdgeS005G018082P01LogP4 q11EdgeS005G018082P01LogP3_exact hBridge19
theorem q11EdgeS005G018082P01LogP5_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P01LogP5 := by
  have hBridge1 : q11EdgeS005G018082P01LogP5 = N3.frac (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249) (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625) := by simp only [q11EdgeS005G018082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P01LogP4 = N3.frac (25034400442401900604259384727205266342829267947645952029734301311551380367215201) (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625) := by simp only [q11EdgeS005G018082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge10 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge9.trans hBridge8
  have hInt11 : (563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25034400442401900604259384727205266342829267947645952029734301311551380367215201 : Int) * (70734990363067387449 : Int) * (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 : Int) = (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249 : Int) * 563769131521711848483042248353253332583587026631825959011480605781194016812843566602007389250390625 * 4872763386236231354388025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogP4 * (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249) (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249 : Int) * 2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 = (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249 : Int) * 2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P01LogP4 * (q11EdgeS005G018082P01LogY ^ 2)) = q11EdgeS005G018082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 4 q11EdgeS005G018082P01LogP4 q11EdgeS005G018082P01LogP5 q11EdgeS005G018082P01LogP4_exact hBridge19
theorem q11EdgeS005G018082P01LogP6_exact : (q11EdgeS005G018082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P01LogP6 := by
  have hBridge1 : q11EdgeS005G018082P01LogP6 = N3.frac (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801) (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625) := by simp only [q11EdgeS005G018082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P01LogP5 = N3.frac (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249) (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625) := by simp only [q11EdgeS005G018082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge10 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge9.trans hBridge8
  have hInt11 : (2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1770808074038468380198229390945646497153952446229290029168745418985585317567497445637483278629412249 : Int) * (70734990363067387449 : Int) * (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 : Int) = (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801 : Int) * 2747113582369195904832082497290555789371109421394672641249296111298146965281753998270558649143138433309024989586539072265625 * 4872763386236231354388025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P01LogP5 * (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801) (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801 : Int) * 13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 = (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801 : Int) * 13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P01LogP5 * (q11EdgeS005G018082P01LogY ^ 2)) = q11EdgeS005G018082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01LogY ^ 2) 5 q11EdgeS005G018082P01LogP5 q11EdgeS005G018082P01LogP6 q11EdgeS005G018082P01LogP5_exact hBridge19
def q11EdgeS005G018082P01LogPositive : QI := ⟨((4189203095 : Rat) / 549755813888), ((523650387 : Rat) / 68719476736)⟩
theorem q11EdgeS005G018082P01LogPositive_exact : logPos q11EdgeS005G018082P01LogArgument q11EdgeS005G018082P01LogK = q11EdgeS005G018082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P01LogArgument q11EdgeS005G018082P01LogK q11EdgeS005G018082P01LogDown q11EdgeS005G018082P01LogUp q11EdgeS005G018082P01LogY q11EdgeS005G018082P01LogH0 q11EdgeS005G018082P01LogP6 q11EdgeS005G018082P01LogPositive
    q11EdgeS005G018082P01LogDown_exact q11EdgeS005G018082P01LogUp_exact q11EdgeS005G018082P01LogY_exact q11EdgeS005G018082P01LogH0_exact q11EdgeS005G018082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01LogDown = N3.frac (1107922037419) (1099511627776) := by simp only [q11EdgeS005G018082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P01LogUp = N3.frac (276980509355) (274877906944) := by simp only [q11EdgeS005G018082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P01LogY = N3.frac (8410409643) (2207433665195) := by simp only [q11EdgeS005G018082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P01LogH0 = N3.frac (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068) (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125) := by simp only [q11EdgeS005G018082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P01LogP6 = N3.frac (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801) (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625) := by simp only [q11EdgeS005G018082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1107922037419 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2207433665195 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2207433665195 ≤ (8410409643 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8410409643 : Int) * (211528769391914572423785039952663702624107471040261658442455022106727598493618642101561835895331051394817017520316932951691068 : Int) * (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) = (1779043601865681566145223582577023068085877878705359893407596078520199969544962501495541449974875813328297644373373481313087011464168724 : Int) * 2207433665195 * 211527745842428084672070352291372795781575425447389793376195800569957316326695057866833015984021659364794924198163508564453125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0) = N3.frac (1779043601865681566145223582577023068085877878705359893407596078520199969544962501495541449974875813328297644373373481313087011464168724) (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1779043601865681566145223582577023068085877878705359893407596078520199969544962501495541449974875813328297644373373481313087011464168724 : Int) * (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) = (3558087203731363132290447165154046136171755757410719786815192157040399939089925002991082899949751626656595288746746962626174022928337448 : Int) * 1 * 466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) = N3.frac (3558087203731363132290447165154046136171755757410719786815192157040399939089925002991082899949751626656595288746746962626174022928337448) (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29548783159029827764624327193557178301507736286167512999741956023586032194613879011987593113790432456573594892712407197684047011697985804523166350816307373046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8410409643 : Int) * (125258092051952981603380031510212385225962184026488096517201897636892592018367101181517224643600645458296148694829462801 : Int) * (29548783159029827764624327193557178301507736286167512999741956023586032194613879011987593113790432456573594892712407197684047011697985804523166350816307373046875 : Int) = (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * 2207433665195 * 13386034482000867301547726495217409685984988091318449799004428209071536785611598135517848722020125554160047844360114834088944013205779264922119140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) = N3.frac (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043) (29548783159029827764624327193557178301507736286167512999741956023586032194613879011987593113790432456573594892712407197684047011697985804523166350816307373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2207433665195 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (8410409643 : Int) * (8410409643 : Int) * (4872763386236231354388025 : Int) = (70734990363067387449 : Int) * 2207433665195 * 2207433665195 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) = N3.frac (70734990363067387449) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082P01LogY ^ 2) = (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogY) := pow_two q11EdgeS005G018082P01LogY
  have hBridge38 : (q11EdgeS005G018082P01LogY ^ 2) = N3.frac (70734990363067387449) (4872763386236231354388025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4872763386236231354388025 - (70734990363067387449 : Int) * 1) * (4872763386236231354388025 : Int) = (4872692651245868287000576 : Int) * 1 * 4872763386236231354388025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2)) = N3.frac (4872692651245868287000576) (4872763386236231354388025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29548783159029827764624327193557178301507736286167512999741956023586032194613879011987593113790432456573594892712407197684047011697985804523166350816307373046875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4872763386236231354388025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (29548354217025810454593194179706265565539364502779445159900787696529321402718437866334372158486893736252912071467726653201664979166208466919900368076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4872692651245868287000576 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * 4872763386236231354388025 * (29548354217025810454593194179706265565539364502779445159900787696529321402718437866334372158486893736252912071467726653201664979166208466919900368076800000000000 : Int) = (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * 29548783159029827764624327193557178301507736286167512999741956023586032194613879011987593113790432456573594892712407197684047011697985804523166350816307373046875 * (4872692651245868287000576 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))) = N3.frac (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043) (29548354217025810454593194179706265565539364502779445159900787696529321402718437866334372158486893736252912071467726653201664979166208466919900368076800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (29548354217025810454593194179706265565539364502779445159900787696529321402718437866334372158486893736252912071467726653201664979166208466919900368076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * (14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 : Int) = (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * 1 * 29548354217025810454593194179706265565539364502779445159900787696529321402718437866334372158486893736252912071467726653201664979166208466919900368076800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2)))) = N3.frac (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043) (14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082P01LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((276980509355 : Int) * 1099511627776 - (1107922037419 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082P01LogUp - q11EdgeS005G018082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1107922037419 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1107922037419 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1107922037419 : Int) = (1 : Int) * 1099511627776 * (1107922037419 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082P01LogUp - q11EdgeS005G018082P01LogDown) / q11EdgeS005G018082P01LogDown) = N3.frac (1) (1107922037419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3558087203731363132290447165154046136171755757410719786815192157040399939089925002991082899949751626656595288746746962626174022928337448 : Int) * 14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 - (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * 466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375) * (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 : Int) = (8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713 : Int) * 466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 * 14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) = N3.frac (8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713) (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713 : Int) * 1 + (0 : Int) * 1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000) * (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 : Int) = (8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713 : Int) * 1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogK : Rat) * L2.lo)) = N3.frac (8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713) (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3558087203731363132290447165154046136171755757410719786815192157040399939089925002991082899949751626656595288746746962626174022928337448 : Int) * 14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 + (1053471865257527013459669018407134097682463086489716054372989555263220368466539500890989159513136106803478083332755578182040190043 : Int) * 466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375) * (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) = (1733746537011377371870410241905269445401334942516158917910076833054421906444830513609064252643626218291609532956660093334354003362741956198270073537495248763667 : Int) * 466933467295387449885872057407439917170237276046673124238249629518108148783742485608075822700644951087895055072284270198331534609521484375 * 14774177108512905227296597089853132782769682251389722579950393848264660701359218933167186079243446868126456035733863326600832489583104233459950184038400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) = N3.frac (1733746537011377371870410241905269445401334942516158917910076833054421906444830513609064252643626218291609532956660093334354003362741956198270073537495248763667) (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1107922037419 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1733746537011377371870410241905269445401334942516158917910076833054421906444830513609064252643626218291609532956660093334354003362741956198270073537495248763667 : Int) * 1107922037419 + (1 : Int) * 227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000) * (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) = (1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667 : Int) * 227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 * 1107922037419 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogUp - q11EdgeS005G018082P01LogDown) / q11EdgeS005G018082P01LogDown)) = N3.frac (1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667) (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667 : Int) * 1 + (0 : Int) * 227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000) * (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Int) = (1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667 : Int) * 227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogUp - q11EdgeS005G018082P01LogDown) / q11EdgeS005G018082P01LogDown)) + ((q11EdgeS005G018082P01LogK : Rat) * L2.hi)) = N3.frac (1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667) (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 : Nat) := by decide +kernel
  have hInt113 : (8378406190 : Int) * 1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 ≤ (8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (8668732685056886859352051209364112559757015552508005560715685514229010216904736295671880871707595154714200581646088136106747056365974156158106008647442054551713 : Int) * 1099511627776 < ((8378406190 : Int)+1) * 1137611637355493702501837975918691224273265533357008638656180326316378874004659857853873328101745408845737114751507476148264101697899025976416164170956800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogK : Rat) * L2.lo))) = N3.frac (8378406190) 1099511627776 := root129_rdn_cert (8378406190 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 : Nat) := by decide +kernel
  have hInt117 : ((8378406192 : Int)-1) * 227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 < (1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1733746537216736882546027488001516169907466295228465397544568761446657638521824125263953330626083698687136133970935050955149380670089040989400892670935248763667 : Int) * 1099511627776 ≤ (8378406192 : Int) * 227522327471098740500367595183738244854653106671401727731236065263275774800931971570774665620349081769147422950301495229652820339579805195283232834191360000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogUp - q11EdgeS005G018082P01LogDown) / q11EdgeS005G018082P01LogDown)) + ((q11EdgeS005G018082P01LogK : Rat) * L2.hi))) = N3.frac (8378406192) 1099511627776 := root129_rup_cert (8378406192 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082P01LogPositive.lo = N3.frac (4189203095) (549755813888) := by simp only [q11EdgeS005G018082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082P01LogPositive.hi = N3.frac (523650387) (68719476736) := by simp only [q11EdgeS005G018082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (8378406190 : Int) * 549755813888 = (4189203095 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogK : Rat) * L2.lo))) = q11EdgeS005G018082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (8378406192 : Int) * 68719476736 = (523650387 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P01LogY * q11EdgeS005G018082P01LogP6) / ((1 : Rat) - (q11EdgeS005G018082P01LogY ^ 2))))) + ((q11EdgeS005G018082P01LogUp - q11EdgeS005G018082P01LogDown) / q11EdgeS005G018082P01LogDown)) + ((q11EdgeS005G018082P01LogK : Rat) * L2.hi))) = q11EdgeS005G018082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082P01LogValue : QI := ⟨((4189203095 : Rat) / 549755813888), ((523650387 : Rat) / 68719476736)⟩
theorem q11EdgeS005G018082P01LogValue_exact : logI q11EdgeS005G018082P01LogArgument = q11EdgeS005G018082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P01LogArgument q11EdgeS005G018082P01LogK q11EdgeS005G018082P01LogPositive q11EdgeS005G018082P01LogValue q11EdgeS005G018082P01LogK_exact q11EdgeS005G018082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01LogArgument = N3.frac (97962320868176799787517620064864264391560689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (97218673553400843178367164899949855506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 97218673553400843178367164899949855506250000 < (97962320868176799787517620064864264391560689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P01LogPositive.lo = N3.frac (4189203095) (549755813888) := by simp only [q11EdgeS005G018082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P01LogPositive.hi = N3.frac (523650387) (68719476736) := by simp only [q11EdgeS005G018082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P01LogValue.lo = N3.frac (4189203095) (549755813888) := by simp only [q11EdgeS005G018082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P01LogValue.hi = N3.frac (523650387) (68719476736) := by simp only [q11EdgeS005G018082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4189203095 : Int) * 549755813888 = (4189203095 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P01LogPositive.lo = q11EdgeS005G018082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (523650387 : Int) * 68719476736 = (523650387 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P01LogPositive.hi = q11EdgeS005G018082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P01AtanMagnitude : Rat := ((1213052673981392739367 : Rat) / 9822974298975000000000)
def q11EdgeS005G018082P01AtanReduced : Rat := ((1213052673981392739367 : Rat) / 9822974298975000000000)
def q11EdgeS005G018082P01AtanRatio : Rat := ((1213052673981392739367 : Rat) / 9822974298975000000000)
def q11EdgeS005G018082P01AtanDown : Rat := ((135780210713 : Rat) / 1099511627776)
def q11EdgeS005G018082P01AtanUp : Rat := ((67890105357 : Rat) / 549755813888)
def q11EdgeS005G018082P01AtanIndex : Nat := 0
theorem q11EdgeS005G018082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P01AtanArgument = q11EdgeS005G018082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P01AtanArgument = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9822974298975000000000 ≤ (1213052673981392739367 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P01AtanMagnitude = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1213052673981392739367 : Int) * 9822974298975000000000 = (1213052673981392739367 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P01AtanArgument = q11EdgeS005G018082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P01AtanMagnitude = q11EdgeS005G018082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P01AtanMagnitude = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1213052673981392739367 : Int) * 1 ≤ (1 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P01AtanReduced = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1213052673981392739367 : Int) * 9822974298975000000000 = (1213052673981392739367 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P01AtanMagnitude = q11EdgeS005G018082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P01AtanIndex_exact : atIdx q11EdgeS005G018082P01AtanReduced = q11EdgeS005G018082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P01AtanReduced = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (1213052673981392739367 : Int) * 8 < (1 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G018082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G018082P01AtanIndex]
theorem q11EdgeS005G018082P01AtanRatio_exact : (q11EdgeS005G018082P01AtanReduced - (q11EdgeS005G018082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P01AtanReduced * ((q11EdgeS005G018082P01AtanIndex : Rat) / 4)) = q11EdgeS005G018082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P01AtanReduced = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G018082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G018082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1213052673981392739367 : Int) * 1 - (0 : Int) * 9822974298975000000000) * (9822974298975000000000 : Int) = (1213052673981392739367 : Int) * 9822974298975000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P01AtanReduced - ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1213052673981392739367) (9822974298975000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1213052673981392739367 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9822974298975000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P01AtanReduced * ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P01AtanReduced * ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1213052673981392739367 : Int) * 1 * (9822974298975000000000 : Int) = (1213052673981392739367 : Int) * 9822974298975000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P01AtanReduced - ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P01AtanReduced * ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1213052673981392739367) (9822974298975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P01AtanRatio = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1213052673981392739367 : Int) * 9822974298975000000000 = (1213052673981392739367 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P01AtanReduced - ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P01AtanReduced * ((q11EdgeS005G018082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P01AtanDown_exact : rdn q11EdgeS005G018082P01AtanRatio = q11EdgeS005G018082P01AtanDown := by
  have hBridge1 : q11EdgeS005G018082P01AtanRatio = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9822974298975000000000 : Nat) := by decide +kernel
  have hInt3 : (135780210713 : Int) * 9822974298975000000000 ≤ (1213052673981392739367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1213052673981392739367 : Int) * 1099511627776 < ((135780210713 : Int)+1) * 9822974298975000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P01AtanRatio) = N3.frac (135780210713) 1099511627776 := root129_rdn_cert (135780210713 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (135780210713 : Int) * 1099511627776 = (135780210713 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P01AtanRatio) = q11EdgeS005G018082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P01AtanUp_exact : rup q11EdgeS005G018082P01AtanRatio = q11EdgeS005G018082P01AtanUp := by
  have hBridge1 : q11EdgeS005G018082P01AtanRatio = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9822974298975000000000 : Nat) := by decide +kernel
  have hInt3 : ((135780210714 : Int)-1) * 9822974298975000000000 < (1213052673981392739367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1213052673981392739367 : Int) * 1099511627776 ≤ (135780210714 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P01AtanRatio) = N3.frac (135780210714) 1099511627776 := root129_rup_cert (135780210714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P01AtanUp = N3.frac (67890105357) (549755813888) := by simp only [q11EdgeS005G018082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (135780210714 : Int) * 549755813888 = (67890105357 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P01AtanRatio) = q11EdgeS005G018082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P01AtanH0 : Rat := ((1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G018082P01AtanH1 : Rat := ((349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G018082P01AtanH2 : Rat := ((173034806981613417371662265990116255554678923933897940155588870026349649859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G018082P01AtanH3 : Rat := ((142993893567267678547208653265748196588788005610079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G018082P01AtanH4 : Rat := ((13132257625169520802052615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P01AtanP1 : Rat := ((18436265621266679968369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P01AtanP2 : Rat := ((339895890057899681106372642489827290840520161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P01AtanP3 : Rat := ((6266410912684295015457674981286149367574164125327307860958986787409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P01AtanP4 : Rat := ((115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P01AtanP5 : Rat := ((2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P01AtanP6 : Rat := ((39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P01AtanH6_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 6 0 = q11EdgeS005G018082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P01AtanH5_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 5 1 = q11EdgeS005G018082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-18436265621266679968369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH6)) = q11EdgeS005G018082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P01AtanDown ^ 2) 5 0 q11EdgeS005G018082P01AtanH6 q11EdgeS005G018082P01AtanH5 q11EdgeS005G018082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c6069648614a10f : q11EdgeS005G018082P01AtanH4 = N3.frac (13132257625169520802052615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanH4_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 4 2 = q11EdgeS005G018082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH4 = N3.frac (13132257625169520802052615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1c6069648614a10f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18436265621266679968369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18436265621266679968369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH5) = N3.frac (-18436265621266679968369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18436265621266679968369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13132257625169520802052615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH5)) = N3.frac (13132257625169520802052615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13132257625169520802052615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13132257625169520802052615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH5)) = q11EdgeS005G018082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P01AtanDown ^ 2) 4 1 q11EdgeS005G018082P01AtanH5 q11EdgeS005G018082P01AtanH4 q11EdgeS005G018082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb2d8b95b99358f2 : q11EdgeS005G018082P01AtanH3 = N3.frac (142993893567267678547208653265748196588788005610079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanH3_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 3 3 = q11EdgeS005G018082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH3 = N3.frac (142993893567267678547208653265748196588788005610079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb2d8b95b99358f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P01AtanH4 = N3.frac (13132257625169520802052615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1c6069648614a10f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18436265621266679968369 : Int) * (13132257625169520802052615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-242109789784530050708020739023403193878473734935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH4) = N3.frac (-242109789784530050708020739023403193878473734935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-242109789784530050708020739023403193878473734935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142993893567267678547208653265748196588788005610079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH4)) = N3.frac (142993893567267678547208653265748196588788005610079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142993893567267678547208653265748196588788005610079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142993893567267678547208653265748196588788005610079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH4)) = q11EdgeS005G018082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P01AtanDown ^ 2) 3 2 q11EdgeS005G018082P01AtanH4 q11EdgeS005G018082P01AtanH3 q11EdgeS005G018082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_792d39d0b9eaa8c1 : q11EdgeS005G018082P01AtanH2 = N3.frac (173034806981613417371662265990116255554678923933897940155588870026349649859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanH2_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 2 4 = q11EdgeS005G018082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH2 = N3.frac (173034806981613417371662265990116255554678923933897940155588870026349649859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_792d39d0b9eaa8c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P01AtanH3 = N3.frac (142993893567267678547208653265748196588788005610079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb2d8b95b99358f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18436265621266679968369 : Int) * (142993893567267678547208653265748196588788005610079 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-376610486289326251416837316686535502448396371357667339690028780323941593 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH3) = N3.frac (-376610486289326251416837316686535502448396371357667339690028780323941593) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-376610486289326251416837316686535502448396371357667339690028780323941593 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173034806981613417371662265990116255554678923933897940155588870026349649859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH3)) = N3.frac (173034806981613417371662265990116255554678923933897940155588870026349649859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173034806981613417371662265990116255554678923933897940155588870026349649859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173034806981613417371662265990116255554678923933897940155588870026349649859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH3)) = q11EdgeS005G018082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P01AtanDown ^ 2) 2 3 q11EdgeS005G018082P01AtanH3 q11EdgeS005G018082P01AtanH2 q11EdgeS005G018082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00216867b44d54f9 : q11EdgeS005G018082P01AtanH1 = N3.frac (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanH1_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 1 5 = q11EdgeS005G018082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH1 = N3.frac (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00216867b44d54f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P01AtanH2 = N3.frac (173034806981613417371662265990116255554678923933897940155588870026349649859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_792d39d0b9eaa8c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18436265621266679968369 : Int) * (173034806981613417371662265990116255554678923933897940155588870026349649859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-3190115663237635142654093900605798736287172398513751166597841335204594108618064574259932345309971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH2) = N3.frac (-3190115663237635142654093900605798736287172398513751166597841335204594108618064574259932345309971) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-3190115663237635142654093900605798736287172398513751166597841335204594108618064574259932345309971 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH2)) = N3.frac (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH2)) = q11EdgeS005G018082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P01AtanDown ^ 2) 1 4 q11EdgeS005G018082P01AtanH2 q11EdgeS005G018082P01AtanH1 q11EdgeS005G018082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fdd2b4092448c5ac : q11EdgeS005G018082P01AtanH0 = N3.frac (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanH0_exact : hsum (-q11EdgeS005G018082P01AtanDown ^ 2) 0 6 = q11EdgeS005G018082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge8 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (-18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P01AtanH0 = N3.frac (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdd2b4092448c5ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P01AtanH1 = N3.frac (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00216867b44d54f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18436265621266679968369 : Int) * (349247745263712528452524487617370300173159073790333955874664023955461660645187626179528811999225069 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-6438824199310286244796132968371992510384861222910074169822210926066200292973386085553897458921912358145330338053431842461 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH1) = N3.frac (-6438824199310286244796132968371992510384861222910074169822210926066200292973386085553897458921912358145330338053431842461) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-6438824199310286244796132968371992510384861222910074169822210926066200292973386085553897458921912358145330338053431842461 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH1)) = N3.frac (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P01AtanDown ^ 2)) * q11EdgeS005G018082P01AtanH1)) = q11EdgeS005G018082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P01AtanDown ^ 2) 0 5 q11EdgeS005G018082P01AtanH1 q11EdgeS005G018082P01AtanH0 q11EdgeS005G018082P01AtanH1_exact hBridge33
theorem q11EdgeS005G018082P01AtanP0_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a5937a15dbbea79 : q11EdgeS005G018082P01AtanP1 = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanP1_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP1 = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a5937a15dbbea79
  have hBridge2 : q11EdgeS005G018082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge10 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18436265621266679968369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P01AtanP0 * (q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18436265621266679968369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18436265621266679968369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P01AtanP0 * (q11EdgeS005G018082P01AtanDown ^ 2)) = q11EdgeS005G018082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01AtanDown ^ 2) 0 q11EdgeS005G018082P01AtanP0 q11EdgeS005G018082P01AtanP1 q11EdgeS005G018082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d27de033e3651e55 : q11EdgeS005G018082P01AtanP2 = N3.frac (339895890057899681106372642489827290840520161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanP2_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP2 = N3.frac (339895890057899681106372642489827290840520161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d27de033e3651e55
  have hBridge2 : q11EdgeS005G018082P01AtanP1 = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a5937a15dbbea79
  have hBridge3 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge10 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18436265621266679968369 : Int) * (18436265621266679968369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (339895890057899681106372642489827290840520161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P01AtanP1 * (q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (339895890057899681106372642489827290840520161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339895890057899681106372642489827290840520161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (339895890057899681106372642489827290840520161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P01AtanP1 * (q11EdgeS005G018082P01AtanDown ^ 2)) = q11EdgeS005G018082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01AtanDown ^ 2) 1 q11EdgeS005G018082P01AtanP1 q11EdgeS005G018082P01AtanP2 q11EdgeS005G018082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1cc12be23755ba9 : q11EdgeS005G018082P01AtanP3 = N3.frac (6266410912684295015457674981286149367574164125327307860958986787409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanP3_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP3 = N3.frac (6266410912684295015457674981286149367574164125327307860958986787409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1cc12be23755ba9
  have hBridge2 : q11EdgeS005G018082P01AtanP2 = N3.frac (339895890057899681106372642489827290840520161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d27de033e3651e55
  have hBridge3 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge10 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339895890057899681106372642489827290840520161 : Int) * (18436265621266679968369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6266410912684295015457674981286149367574164125327307860958986787409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P01AtanP2 * (q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (6266410912684295015457674981286149367574164125327307860958986787409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6266410912684295015457674981286149367574164125327307860958986787409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6266410912684295015457674981286149367574164125327307860958986787409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P01AtanP2 * (q11EdgeS005G018082P01AtanDown ^ 2)) = q11EdgeS005G018082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01AtanDown ^ 2) 2 q11EdgeS005G018082P01AtanP2 q11EdgeS005G018082P01AtanP3 q11EdgeS005G018082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b30bf56cc06a8717 : q11EdgeS005G018082P01AtanP4 = N3.frac (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanP4_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP4 = N3.frac (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b30bf56cc06a8717
  have hBridge2 : q11EdgeS005G018082P01AtanP3 = N3.frac (6266410912684295015457674981286149367574164125327307860958986787409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1cc12be23755ba9
  have hBridge3 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge10 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6266410912684295015457674981286149367574164125327307860958986787409 : Int) * (18436265621266679968369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P01AtanP3 * (q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P01AtanP3 * (q11EdgeS005G018082P01AtanDown ^ 2)) = q11EdgeS005G018082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01AtanDown ^ 2) 3 q11EdgeS005G018082P01AtanP3 q11EdgeS005G018082P01AtanP4 q11EdgeS005G018082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_058ac9423b9a1fb8 : q11EdgeS005G018082P01AtanP5 = N3.frac (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanP5_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP5 = N3.frac (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_058ac9423b9a1fb8
  have hBridge2 : q11EdgeS005G018082P01AtanP4 = N3.frac (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b30bf56cc06a8717
  have hBridge3 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge10 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115529216078251827284085801053682971078946127211865868732685117211834250012461521047465921 : Int) * (18436265621266679968369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P01AtanP4 * (q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P01AtanP4 * (q11EdgeS005G018082P01AtanDown ^ 2)) = q11EdgeS005G018082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01AtanDown ^ 2) 4 q11EdgeS005G018082P01AtanP4 q11EdgeS005G018082P01AtanP5 q11EdgeS005G018082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23aea8dea7c7f405 : q11EdgeS005G018082P01AtanP6 = N3.frac (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanP6_exact : (q11EdgeS005G018082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P01AtanP6 = N3.frac (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23aea8dea7c7f405
  have hBridge2 : q11EdgeS005G018082P01AtanP5 = N3.frac (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_058ac9423b9a1fb8
  have hBridge3 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135780210713 : Int) * (135780210713 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18436265621266679968369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P01AtanDown ^ 2) = (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanDown) := pow_two q11EdgeS005G018082P01AtanDown
  have hBridge10 : (q11EdgeS005G018082P01AtanDown ^ 2) = N3.frac (18436265621266679968369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2129927314635363936827464417909197387737989963625502593986416905505998331029552177338557944790169780559885452849 : Int) * (18436265621266679968369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P01AtanP5 * (q11EdgeS005G018082P01AtanDown ^ 2)) = N3.frac (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P01AtanP5 * (q11EdgeS005G018082P01AtanDown ^ 2)) = q11EdgeS005G018082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P01AtanDown ^ 2) 5 q11EdgeS005G018082P01AtanP5 q11EdgeS005G018082P01AtanP6 q11EdgeS005G018082P01AtanP5_exact hBridge19
def q11EdgeS005G018082P01AtanSeries : QI := ⟨((2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Rat) / (6435 * 2 ^ 520)), ((2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G018082P01AtanShifted : QI := ⟨((2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Rat) / (6435 * 2 ^ 520)), ((2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G018082P01AtanPositive : QI := ⟨((2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Rat) / (6435 * 2 ^ 520)), ((2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G018082P01AtanValue : QI := ⟨((135096236731 : Rat) / 1099511627776), ((135096236733 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_25ded6afedec7f63 : q11EdgeS005G018082P01AtanSeries.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f774cd182120f68 : q11EdgeS005G018082P01AtanSeries.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanSeries_exact : atser q11EdgeS005G018082P01AtanRatio = q11EdgeS005G018082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P01AtanRatio q11EdgeS005G018082P01AtanDown q11EdgeS005G018082P01AtanUp q11EdgeS005G018082P01AtanH0 q11EdgeS005G018082P01AtanP6 q11EdgeS005G018082P01AtanSeries
    q11EdgeS005G018082P01AtanDown_exact q11EdgeS005G018082P01AtanUp_exact q11EdgeS005G018082P01AtanH0_exact q11EdgeS005G018082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01AtanDown = N3.frac (135780210713) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P01AtanUp = N3.frac (67890105357) (549755813888) := by simp only [q11EdgeS005G018082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P01AtanH0 = N3.frac (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdd2b4092448c5ac
  have hBridge7 : q11EdgeS005G018082P01AtanP6 = N3.frac (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23aea8dea7c7f405
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135780210713 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (135780210713 : Int) * (1271774865453709465634883857173118885282819506227555564681354170561554372605363005256120552414746314202626739788456577378659 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (172681859210801895591387162450248278763100907154324110299349969981029194249162703647530975139804215510872763306564855121525108209373867 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanH0) = N3.frac (172681859210801895591387162450248278763100907154324110299349969981029194249162703647530975139804215510872763306564855121525108209373867) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135780210713 : Int) * (39267905726608819248250626021942064024435409078508038584317387828279467749619496838951278881108304895410046431479885127905034560933281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) = N3.frac (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) / (13 : Rat)) = N3.frac (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((172681859210801895591387162450248278763100907154324110299349969981029194249162703647530975139804215510872763306564855121525108209373867 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanH0) - ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) / (13 : Rat))) = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((172681859210801895591387162450248278763100907154324110299349969981029194249162703647530975139804215510872763306564855121525108209373867 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5331804513817164848451600257893454414715976625538174638642949136593527591294823206365842072417712513673025531003452519087980548937068332114439353 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2713874256329596133778774480321470398866807559550868205793203406074785510504683185108616701484596084803279466121032250741753978981142653814681316525759200213431 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanH0) + ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) / (13 : Rat))) = N3.frac (2713874256329596133778774480321470398866807559550868205793203406074785510504683185108616701484596084803279466121032250741753978981142653814681316525759200213431) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((67890105357 : Int) * 1099511627776 - (135780210713 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082P01AtanUp - q11EdgeS005G018082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2713874256329596133778774480321470398866807559550868205793203406074785510504683185108616701484596084803279466121032250741753978981142653814681316525759200213431 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanH0) + ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P01AtanUp - q11EdgeS005G018082P01AtanDown)) = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082P01AtanSeries.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ded6afedec7f63
  have hBridge52 : q11EdgeS005G018082P01AtanSeries.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f774cd182120f68
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanH0) - ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) / (13 : Rat))) = q11EdgeS005G018082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanH0) + ((q11EdgeS005G018082P01AtanDown * q11EdgeS005G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P01AtanUp - q11EdgeS005G018082P01AtanDown)) = q11EdgeS005G018082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fe5c1b4e1dfc36a1 : q11EdgeS005G018082P01AtanShifted.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bf8935914e94bab : q11EdgeS005G018082P01AtanShifted.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanShifted_exact : atanS q11EdgeS005G018082P01AtanReduced = q11EdgeS005G018082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P01AtanReduced q11EdgeS005G018082P01AtanRatio q11EdgeS005G018082P01AtanIndex q11EdgeS005G018082P01AtanSeries q11EdgeS005G018082P01AtanShifted
    q11EdgeS005G018082P01AtanIndex_exact q11EdgeS005G018082P01AtanRatio_exact q11EdgeS005G018082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01AtanSeries.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ded6afedec7f63
  have hBridge5 : q11EdgeS005G018082P01AtanSeries.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f774cd182120f68
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G018082P01AtanSeries.lo) = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G018082P01AtanSeries.hi) = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G018082P01AtanShifted.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe5c1b4e1dfc36a1
  have hBridge17 : q11EdgeS005G018082P01AtanShifted.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bf8935914e94bab
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G018082P01AtanSeries.lo) = q11EdgeS005G018082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G018082P01AtanSeries.hi) = q11EdgeS005G018082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G018082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bb23d8f16752d4bb : q11EdgeS005G018082P01AtanPositive.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c1f9a8e9f8cd6c1 : q11EdgeS005G018082P01AtanPositive.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P01AtanPositive_exact : atanP q11EdgeS005G018082P01AtanMagnitude = q11EdgeS005G018082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P01AtanMagnitude q11EdgeS005G018082P01AtanReduced q11EdgeS005G018082P01AtanShifted q11EdgeS005G018082P01AtanPositive
    q11EdgeS005G018082P01AtanReduced_exact q11EdgeS005G018082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01AtanMagnitude = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1213052673981392739367 : Int) * 1 ≤ (1 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P01AtanShifted.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe5c1b4e1dfc36a1
  have hBridge10 : q11EdgeS005G018082P01AtanShifted.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bf8935914e94bab
  have hBridge11 : q11EdgeS005G018082P01AtanPositive.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb23d8f16752d4bb
  have hBridge12 : q11EdgeS005G018082P01AtanPositive.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c1f9a8e9f8cd6c1
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt15 : (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P01AtanShifted.lo = q11EdgeS005G018082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P01AtanShifted.hi = q11EdgeS005G018082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P01AtanValue_exact : atanI q11EdgeS005G018082P01AtanArgument = q11EdgeS005G018082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P01AtanArgument q11EdgeS005G018082P01AtanMagnitude q11EdgeS005G018082P01AtanPositive q11EdgeS005G018082P01AtanValue
    q11EdgeS005G018082P01AtanMagnitude_exact q11EdgeS005G018082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01AtanArgument = N3.frac (1213052673981392739367) (9822974298975000000000) := by simp only [q11EdgeS005G018082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9822974298975000000000 ≤ (1213052673981392739367 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P01AtanPositive.lo = N3.frac (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb23d8f16752d4bb
  have hBridge10 : q11EdgeS005G018082P01AtanPositive.hi = N3.frac (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c1f9a8e9f8cd6c1
  have hInt11 : 0 < ((6435 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (135096236731 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) ≤ (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8028976293198314251841750409761477593686616714397014934982702080179274012230100163246341555354847974335183643657271056387021271726763568147537398910561734885376 rfl
  have hInt13 : (2713874256324317647310095487121503314611493039680299388933920613182528990859455592793234826510293901151585930732495955466060560987245553071233618876965905253961 : Int) * 1099511627776 < ((135096236731 : Int)+1) * ((6435 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14058510178271922506112515411282905082877791363814070219743984099750211180351858184457994088473382056304267238244818604347418724662324733319419537116100961501183 rfl
  have hBridge14 : (rdn q11EdgeS005G018082P01AtanPositive.lo) = N3.frac (135096236731) 1099511627776 := root129_rdn_cert (135096236731 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6435 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt16 : ((135096236733 : Int)-1) * ((6435 * 2 ^ 520 : Nat) : Int) < (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13832733542569144105554394288942886115423633374373470483855150981051986068904934279288253671939702888480986272291519761985990944002001376291741101951917381124095 rfl
  have hInt17 : (2713874256349684585700057890330410977040526584728360434841252495430564185539872452247921893250070254576493036955445737043520230599474861538177536641705177495991 : Int) * 1099511627776 ≤ (135096236733 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8254752928901092652399871532101496561140774703837614670871535198877499123677024068416081971888527142158464609610569898748449052387086925175215834074745315262464 rfl
  have hBridge18 : (rup q11EdgeS005G018082P01AtanPositive.hi) = N3.frac (135096236733) 1099511627776 := root129_rup_cert (135096236733 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082P01AtanValue.lo = N3.frac (135096236731) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082P01AtanValue.hi = N3.frac (135096236733) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (135096236731 : Int) * 1099511627776 = (135096236731 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082P01AtanPositive.lo) = q11EdgeS005G018082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (135096236733 : Int) * 1099511627776 = (135096236733 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082P01AtanPositive.hi) = q11EdgeS005G018082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082P01 : EV := ⟨⟨((-166018523 : Rat) / 1099511627776), ((-20752315 : Rat) / 137438953472)⟩, ⟨((4189203095 : Rat) / 1099511627776), ((523650387 : Rat) / 137438953472)⟩, ⟨((135096236731 : Rat) / 1099511627776), ((135096236733 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G018082P01AtU_exact : edge q11EdgeS005G018082P01U q11EdgeS005G018082Y = q11EdgeS005G018082P01 := by
  refine q11Edge082_exact q11EdgeS005G018082P01U q11EdgeS005G018082Y q11EdgeS005G018082P01LogArgument q11EdgeS005G018082P01AtanArgument q11EdgeS005G018082P01LogValue q11EdgeS005G018082P01AtanValue q11EdgeS005G018082P01
    q11EdgeS005G018082P01LogArgument_exact q11EdgeS005G018082P01AtanArgument_exact q11EdgeS005G018082P01LogValue_exact q11EdgeS005G018082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P01U = N3.frac (1213052673981392739367) (9859953019837409102500) := by simp only [q11EdgeS005G018082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (9859953019837409102500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 9859953019837409102500 ≤ (1213052673981392739367 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P01LogValue.lo = N3.frac (4189203095) (549755813888) := by simp only [q11EdgeS005G018082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P01LogValue.hi = N3.frac (523650387) (68719476736) := by simp only [q11EdgeS005G018082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (4189203095 : Int) * (1099511627776 : Int) = (4189203095 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) = N3.frac (4189203095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (523650387 : Int) * (137438953472 : Int) = (523650387 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) = N3.frac (523650387) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P01AtanValue.lo = N3.frac (135096236731) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P01AtanValue.hi = N3.frac (135096236733) (1099511627776) := by simp only [q11EdgeS005G018082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((4189203095 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1095322424681 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1095322424681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10841132994636316501148214231040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1213052673981392739367 : Int) * (-1095322424681 : Int) * (10841132994636316501148214231040000 : Int) = (-1328683796131069697160791121116927 : Int) * 9859953019837409102500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1328683796131069697160791121116927) (10841132994636316501148214231040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (135096236731 : Int) * (33878540608238489066088169472 : Int) = (4147021441552673033283515625 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.lo) = N3.frac (4147021441552673033283515625) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10841132994636316501148214231040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10841132994636316501148214231040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1328683796131069697160791121116927 : Int) * 33878540608238489066088169472 + (4147021441552673033283515625 : Int) * 10841132994636316501148214231040000) * (10841132994636316501148214231040000 : Int) = (-1636934834214326510066121116927 : Int) * 10841132994636316501148214231040000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.lo)) = N3.frac (-1636934834214326510066121116927) (10841132994636316501148214231040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((523650387 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-136915303085 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) - (1 : Rat)) = N3.frac (-136915303085) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (271028324865907912528705355776000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1213052673981392739367 : Int) * (-136915303085 : Int) * (271028324865907912528705355776000 : Int) = (-33217094903246416112170243209439 : Int) * 9859953019837409102500 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) - (1 : Rat))) = N3.frac (-33217094903246416112170243209439) (271028324865907912528705355776000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (135096236733 : Int) * (33878540608238489066088169472 : Int) = (4147021441614066622652109375 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.hi) = N3.frac (4147021441614066622652109375) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (271028324865907912528705355776000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (271028324865907912528705355776000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-33217094903246416112170243209439 : Int) * 33878540608238489066088169472 + (4147021441614066622652109375 : Int) * 271028324865907912528705355776000) * (271028324865907912528705355776000 : Int) = (-40923370333883130953368209439 : Int) * 271028324865907912528705355776000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.hi)) = N3.frac (-40923370333883130953368209439) (271028324865907912528705355776000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10841132994636316501148214231040000 : Nat) := by decide +kernel
  have hInt79 : (-166018523 : Int) * 10841132994636316501148214231040000 ≤ (-1636934834214326510066121116927 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1636934834214326510066121116927 : Int) * 1099511627776 < ((-166018523 : Int)+1) * 10841132994636316501148214231040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.lo))) = N3.frac (-166018523) 1099511627776 := root129_rdn_cert (-166018523 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (271028324865907912528705355776000 : Nat) := by decide +kernel
  have hInt83 : ((-166018520 : Int)-1) * 271028324865907912528705355776000 < (-40923370333883130953368209439 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-40923370333883130953368209439 : Int) * 1099511627776 ≤ (-166018520 : Int) * 271028324865907912528705355776000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.hi))) = N3.frac (-166018520) 1099511627776 := root129_rup_cert (-166018520 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P01.g.lo = N3.frac (-166018523) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-166018523 : Int) * 1099511627776 = (-166018523 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.lo))) = q11EdgeS005G018082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P01.g.hi = N3.frac (-20752315) (137438953472) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-166018520 : Int) * 137438953472 = (-20752315 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P01AtanValue.hi))) = q11EdgeS005G018082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P01.l.lo = N3.frac (4189203095) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4189203095 : Int) * 1099511627776 = (4189203095 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.lo) = q11EdgeS005G018082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P01.l.hi = N3.frac (523650387) (137438953472) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (523650387 : Int) * 137438953472 = (523650387 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P01LogValue.hi) = q11EdgeS005G018082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P01.a.lo = N3.frac (135096236731) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (135096236731 : Int) * 1099511627776 = (135096236731 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P01AtanValue.lo = q11EdgeS005G018082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P01.a.hi = N3.frac (135096236733) (1099511627776) := by simp only [q11EdgeS005G018082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (135096236733 : Int) * 1099511627776 = (135096236733 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P01AtanValue.hi = q11EdgeS005G018082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P01_exact : edge (q11EdgeS005G018082X - pinnedEdge 1) q11EdgeS005G018082Y = q11EdgeS005G018082P01 := by
  rw [q11EdgeS005G018082P01U_exact]
  exact q11EdgeS005G018082P01AtU_exact

end Li2Lean.P0.Q11Data
end
