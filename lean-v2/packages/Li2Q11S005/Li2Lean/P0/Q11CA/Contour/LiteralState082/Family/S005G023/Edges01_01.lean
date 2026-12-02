/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G023.Coordinates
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

def q11EdgeS005G023082P01U : Rat := ((-2066931383844449037017 : Rat) / 16105162573961251022500)
def q11EdgeS005G023082P01LogArgument : Rat := ((182639287980796620339352851185140938636258289 : Rat) / 259376261533722188311573965313257295506250000)
def q11EdgeS005G023082P01AtanArgument : Rat := ((-2066931383844449037017 : Rat) / 13355413982175000000000)
theorem q11EdgeS005G023082P01U_exact : q11EdgeS005G023082X - pinnedEdge 1 = q11EdgeS005G023082P01U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (12 : Int) * 32210325147922502045000) * (16105162573961251022500 : Int) = (-2066931383844449037017 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 1) = N3.frac (-2066931383844449037017) (16105162573961251022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P01U = N3.frac (-2066931383844449037017) (16105162573961251022500) := by simp only [q11EdgeS005G023082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2066931383844449037017 : Int) * 16105162573961251022500 = (-2066931383844449037017 : Int) * 16105162573961251022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 1) = q11EdgeS005G023082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P01LogArgument_exact : q11EdgeS005G023082P01U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P01LogArgument := by
  have hBridge1 : q11EdgeS005G023082P01U = N3.frac (-2066931383844449037017) (16105162573961251022500) := by simp only [q11EdgeS005G023082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2066931383844449037017 : Int) * (-2066931383844449037017 : Int) * (259376261533722188311573965313257295506250000 : Int) = (4272205345521129121622226185140938636258289 : Int) * 16105162573961251022500 * 16105162573961251022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01U * q11EdgeS005G023082P01U) = N3.frac (4272205345521129121622226185140938636258289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01U ^ 2) = (q11EdgeS005G023082P01U * q11EdgeS005G023082P01U) := pow_two q11EdgeS005G023082P01U
  have hBridge8 : (q11EdgeS005G023082P01U ^ 2) = N3.frac (4272205345521129121622226185140938636258289) (259376261533722188311573965313257295506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4272205345521129121622226185140938636258289 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 259376261533722188311573965313257295506250000) * (259376261533722188311573965313257295506250000 : Int) = (182639287980796620339352851185140938636258289 : Int) * 259376261533722188311573965313257295506250000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P01U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P01LogArgument = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (182639287980796620339352851185140938636258289 : Int) * 259376261533722188311573965313257295506250000 = (182639287980796620339352851185140938636258289 : Int) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P01U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P01AtanArgument_exact : q11EdgeS005G023082P01U / q11EdgeS005G023082Y = q11EdgeS005G023082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P01U = N3.frac (-2066931383844449037017) (16105162573961251022500) := by simp only [q11EdgeS005G023082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2066931383844449037017 : Int) * 6442065029584500409 * (13355413982175000000000 : Int) = (-2066931383844449037017 : Int) * 16105162573961251022500 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01U / q11EdgeS005G023082Y) = N3.frac (-2066931383844449037017) (13355413982175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P01AtanArgument = N3.frac (-2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2066931383844449037017 : Int) * 13355413982175000000000 = (-2066931383844449037017 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P01U / q11EdgeS005G023082Y) = q11EdgeS005G023082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P01LogK : Int := 0
def q11EdgeS005G023082P01LogDown : Rat := ((774218965283 : Rat) / 1099511627776)
def q11EdgeS005G023082P01LogUp : Rat := ((193554741321 : Rat) / 274877906944)
def q11EdgeS005G023082P01LogY : Rat := ((-325292662493 : Rat) / 1873730593059)
theorem q11EdgeS005G023082P01LogK_exact : logRed q11EdgeS005G023082P01LogArgument = q11EdgeS005G023082P01LogK := by
  have hBridge1 : q11EdgeS005G023082P01LogArgument = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259376261533722188311573965313257295506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (108510036002835305765547761532294932200518609 : Int) * 182639287980796620339352851185140938636258289 + (-76407129924462386409518751968688400632030572 : Int) * 259376261533722188311573965313257295506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P01LogArgument.num = (182639287980796620339352851185140938636258289 : Int) ∧ q11EdgeS005G023082P01LogArgument.den = (259376261533722188311573965313257295506250000 : Nat) := N3.canonical hInt2 (108510036002835305765547761532294932200518609) (-76407129924462386409518751968688400632030572) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 182639287980796620339352851185140938636258289 := by decide +kernel
  have hInt6 : (182639287980796620339352851185140938636258289 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 182639287980796620339352851185140938636258289 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259376261533722188311573965313257295506250000 := by decide +kernel
  have hInt9 : (259376261533722188311573965313257295506250000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259376261533722188311573965313257295506250000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (182639287980796620339352851185140938636258289 : Int) * 1 * (259376261533722188311573965313257295506250000 : Int) = (182639287980796620339352851185140938636258289 : Int) * 259376261533722188311573965313257295506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P01LogArgument / pow2z (0 : Int)) = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259376261533722188311573965313257295506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (182639287980796620339352851185140938636258289 : Int) * 3 ≤ (4 : Int) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259376261533722188311573965313257295506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259376261533722188311573965313257295506250000 ≤ (182639287980796620339352851185140938636258289 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 182639287980796620339352851185140938636258289 : Int) - (Nat.log2 259376261533722188311573965313257295506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082P01LogDown_exact : rdn (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK) = q11EdgeS005G023082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogArgument = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182639287980796620339352851185140938636258289 : Int) * 1 * (259376261533722188311573965313257295506250000 : Int) = (182639287980796620339352851185140938636258289 : Int) * 259376261533722188311573965313257295506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK) = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259376261533722188311573965313257295506250000 : Nat) := by decide +kernel
  have hInt17 : (774218965283 : Int) * 259376261533722188311573965313257295506250000 ≤ (182639287980796620339352851185140938636258289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (182639287980796620339352851185140938636258289 : Int) * 1099511627776 < ((774218965283 : Int)+1) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK)) = N3.frac (774218965283) 1099511627776 := root129_rdn_cert (774218965283 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P01LogDown = N3.frac (774218965283) (1099511627776) := by simp only [q11EdgeS005G023082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774218965283 : Int) * 1099511627776 = (774218965283 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK)) = q11EdgeS005G023082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P01LogUp_exact : rup (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK) = q11EdgeS005G023082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogArgument = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182639287980796620339352851185140938636258289 : Int) * 1 * (259376261533722188311573965313257295506250000 : Int) = (182639287980796620339352851185140938636258289 : Int) * 259376261533722188311573965313257295506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK) = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259376261533722188311573965313257295506250000 : Nat) := by decide +kernel
  have hInt17 : ((774218965284 : Int)-1) * 259376261533722188311573965313257295506250000 < (182639287980796620339352851185140938636258289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (182639287980796620339352851185140938636258289 : Int) * 1099511627776 ≤ (774218965284 : Int) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK)) = N3.frac (774218965284) 1099511627776 := root129_rup_cert (774218965284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P01LogUp = N3.frac (193554741321) (274877906944) := by simp only [q11EdgeS005G023082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (774218965284 : Int) * 274877906944 = (193554741321 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P01LogArgument / pow2z q11EdgeS005G023082P01LogK)) = q11EdgeS005G023082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P01LogY_exact : logCoordinate q11EdgeS005G023082P01LogDown = q11EdgeS005G023082P01LogY := by
  have hBridge1 : q11EdgeS005G023082P01LogDown = N3.frac (774218965283) (1099511627776) := by simp only [q11EdgeS005G023082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((774218965283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-325292662493 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P01LogDown - (1 : Rat)) = N3.frac (-325292662493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((774218965283 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1873730593059 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P01LogDown + (1 : Rat)) = N3.frac (1873730593059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-325292662493 : Int) * 1099511627776 * (1873730593059 : Int) = (-325292662493 : Int) * 1099511627776 * (1873730593059 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P01LogDown - (1 : Rat)) / (q11EdgeS005G023082P01LogDown + (1 : Rat))) = N3.frac (-325292662493) (1873730593059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P01LogDown = ((q11EdgeS005G023082P01LogDown - (1 : Rat)) / (q11EdgeS005G023082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P01LogDown = N3.frac (-325292662493) (1873730593059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-325292662493 : Int) * 1873730593059 = (-325292662493 : Int) * 1873730593059 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P01LogDown = q11EdgeS005G023082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P01LogH0 : Rat := ((69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724 : Rat) / 68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795)
def q11EdgeS005G023082P01LogH1 : Rat := ((6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121 : Rat) / 19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195)
def q11EdgeS005G023082P01LogH2 : Rat := ((1135226370168669820781077396070136585573475556803354785980406336866524090144 : Rat) / 5553699294579851515682621773338405373734071128302157114833252007828226540595)
def q11EdgeS005G023082P01LogH3 : Rat := ((46281601029866672929926925796466417111650216160845 : Rat) / 316372015569889579336970406365621358592394871037599)
def q11EdgeS005G023082P01LogH4 : Rat := ((1465624723535689397389916 : Rat) / 12873176563005850149584097)
def q11EdgeS005G023082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P01LogP1 : Rat := ((105815316271784808975049 : Rat) / 3510866335365231858977481)
def q11EdgeS005G023082P01LogP2 : Rat := ((11196881157697846965255874490571875461904552401 : Rat) / 12326182424800892701440405442816416568534865105361)
def q11EdgeS005G023082P01LogP3 : Rat := ((1184801520959385715709426215473780527632026322921630401886295922042649 : Rat) / 43275578918804037784539909922117444470655099701055769725973392268791375641)
def q11EdgeS005G023082P01LogP4 : Rat := ((125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801 : Rat) / 151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321)
def q11EdgeS005G023082P01LogP5 : Rat := ((13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249 : Rat) / 533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401)
def q11EdgeS005G023082P01LogP6 : Rat := ((1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201 : Rat) / 1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881)
theorem q11EdgeS005G023082P01LogH6_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 6 0 = q11EdgeS005G023082P01LogH6 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P01LogH5_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 5 1 = q11EdgeS005G023082P01LogH5 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105815316271784808975049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3510866335365231858977481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH6)) = q11EdgeS005G023082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 5 0 q11EdgeS005G023082P01LogH6 q11EdgeS005G023082P01LogH5 q11EdgeS005G023082P01LogH6_exact hBridge32
theorem q11EdgeS005G023082P01LogH4_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 4 2 = q11EdgeS005G023082P01LogH4 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH4 = N3.frac (1465624723535689397389916) (12873176563005850149584097) := by simp only [q11EdgeS005G023082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38619529689017550448752291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105815316271784808975049 : Int) * (1 : Int) * (38619529689017550448752291 : Int) = (105815316271784808975049 : Int) * 3510866335365231858977481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH5) = N3.frac (105815316271784808975049) (38619529689017550448752291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38619529689017550448752291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12873176563005850149584097 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38619529689017550448752291 + (105815316271784808975049 : Int) * 9) * (12873176563005850149584097 : Int) = (1465624723535689397389916 : Int) * 9 * 38619529689017550448752291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH5)) = N3.frac (1465624723535689397389916) (12873176563005850149584097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12873176563005850149584097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12873176563005850149584097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1465624723535689397389916 : Int) * 12873176563005850149584097 = (1465624723535689397389916 : Int) * 12873176563005850149584097 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH5)) = q11EdgeS005G023082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 4 1 q11EdgeS005G023082P01LogH5 q11EdgeS005G023082P01LogH4 q11EdgeS005G023082P01LogH5_exact hBridge32
theorem q11EdgeS005G023082P01LogH3_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 3 3 = q11EdgeS005G023082P01LogH3 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH3 = N3.frac (46281601029866672929926925796466417111650216160845) (316372015569889579336970406365621358592394871037599) := by simp only [q11EdgeS005G023082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P01LogH4 = N3.frac (1465624723535689397389916) (12873176563005850149584097) := by simp only [q11EdgeS005G023082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12873176563005850149584097 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45196002224269939905281486623660194084627838719657 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105815316271784808975049 : Int) * (1465624723535689397389916 : Int) * (45196002224269939905281486623660194084627838719657 : Int) = (155085543656676146377919881829460432431768205884 : Int) * 3510866335365231858977481 * 12873176563005850149584097 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH4) = N3.frac (155085543656676146377919881829460432431768205884) (45196002224269939905281486623660194084627838719657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45196002224269939905281486623660194084627838719657 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (316372015569889579336970406365621358592394871037599 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45196002224269939905281486623660194084627838719657 + (155085543656676146377919881829460432431768205884 : Int) * 7) * (316372015569889579336970406365621358592394871037599 : Int) = (46281601029866672929926925796466417111650216160845 : Int) * 7 * 45196002224269939905281486623660194084627838719657 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH4)) = N3.frac (46281601029866672929926925796466417111650216160845) (316372015569889579336970406365621358592394871037599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316372015569889579336970406365621358592394871037599 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (316372015569889579336970406365621358592394871037599 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46281601029866672929926925796466417111650216160845 : Int) * 316372015569889579336970406365621358592394871037599 = (46281601029866672929926925796466417111650216160845 : Int) * 316372015569889579336970406365621358592394871037599 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH4)) = q11EdgeS005G023082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 3 2 q11EdgeS005G023082P01LogH4 q11EdgeS005G023082P01LogH3 q11EdgeS005G023082P01LogH4_exact hBridge32
theorem q11EdgeS005G023082P01LogH2_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 2 4 = q11EdgeS005G023082P01LogH2 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH2 = N3.frac (1135226370168669820781077396070136585573475556803354785980406336866524090144) (5553699294579851515682621773338405373734071128302157114833252007828226540595) := by simp only [q11EdgeS005G023082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P01LogH3 = N3.frac (46281601029866672929926925796466417111650216160845) (316372015569889579336970406365621358592394871037599) := by simp only [q11EdgeS005G023082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (316372015569889579336970406365621358592394871037599 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1110739858915970303136524354667681074746814225660431422966650401565645308119 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105815316271784808975049 : Int) * (46281601029866672929926925796466417111650216160845 : Int) * (1110739858915970303136524354667681074746814225660431422966650401565645308119 : Int) = (4897302250539903528910608280491102165332266228584672602751187060175756405 : Int) * 3510866335365231858977481 * 316372015569889579336970406365621358592394871037599 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH3) = N3.frac (4897302250539903528910608280491102165332266228584672602751187060175756405) (1110739858915970303136524354667681074746814225660431422966650401565645308119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1110739858915970303136524354667681074746814225660431422966650401565645308119 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5553699294579851515682621773338405373734071128302157114833252007828226540595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1110739858915970303136524354667681074746814225660431422966650401565645308119 + (4897302250539903528910608280491102165332266228584672602751187060175756405 : Int) * 5) * (5553699294579851515682621773338405373734071128302157114833252007828226540595 : Int) = (1135226370168669820781077396070136585573475556803354785980406336866524090144 : Int) * 5 * 1110739858915970303136524354667681074746814225660431422966650401565645308119 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH3)) = N3.frac (1135226370168669820781077396070136585573475556803354785980406336866524090144) (5553699294579851515682621773338405373734071128302157114833252007828226540595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5553699294579851515682621773338405373734071128302157114833252007828226540595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5553699294579851515682621773338405373734071128302157114833252007828226540595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1135226370168669820781077396070136585573475556803354785980406336866524090144 : Int) * 5553699294579851515682621773338405373734071128302157114833252007828226540595 = (1135226370168669820781077396070136585573475556803354785980406336866524090144 : Int) * 5553699294579851515682621773338405373734071128302157114833252007828226540595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH3)) = q11EdgeS005G023082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 2 3 q11EdgeS005G023082P01LogH3 q11EdgeS005G023082P01LogH2 q11EdgeS005G023082P01LogH3_exact hBridge32
theorem q11EdgeS005G023082P01LogH1_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 1 5 = q11EdgeS005G023082P01LogH1 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH1 = N3.frac (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121) (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195) := by simp only [q11EdgeS005G023082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P01LogH2 = N3.frac (1135226370168669820781077396070136585573475556803354785980406336866524090144) (5553699294579851515682621773338405373734071128302157114833252007828226540595) := by simp only [q11EdgeS005G023082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5553699294579851515682621773338405373734071128302157114833252007828226540595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105815316271784808975049 : Int) * (1135226370168669820781077396070136585573475556803354785980406336866524090144 : Int) * (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) = (120124337399468052545343263348589531172449117666076168263953708793053805162860635326529179922817056 : Int) * 3510866335365231858977481 * 5553699294579851515682621773338405373734071128302157114833252007828226540595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH2) = N3.frac (120124337399468052545343263348589531172449117666076168263953708793053805162860635326529179922817056) (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 + (120124337399468052545343263348589531172449117666076168263953708793053805162860635326529179922817056 : Int) * 3) * (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) = (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121 : Int) * 3 * 19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH2)) = N3.frac (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121) (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121 : Int) * 19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 = (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121 : Int) * 19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH2)) = q11EdgeS005G023082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 1 4 q11EdgeS005G023082P01LogH2 q11EdgeS005G023082P01LogH1 q11EdgeS005G023082P01LogH2_exact hBridge32
theorem q11EdgeS005G023082P01LogH0_exact : hsum (q11EdgeS005G023082P01LogY ^ 2) 0 6 = q11EdgeS005G023082P01LogH0 := by
  have hBridge1 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge8 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P01LogH0 = N3.frac (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724) (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795) := by simp only [q11EdgeS005G023082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P01LogH1 = N3.frac (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121) (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195) := by simp only [q11EdgeS005G023082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105815316271784808975049 : Int) * (6619556300760146910302065052399888170243998796960138215452520516085609089794244668478318174135264121 : Int) * (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) = (700450443543820830221715202540371182112162302652651951364067472923493537308203229297889080866857826582456218527688913916929 : Int) * 3510866335365231858977481 * 19498295890082036573270165367153895917214649037882186141565700421877665853894152099455366982637341195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH1) = N3.frac (700450443543820830221715202540371182112162302652651951364067472923493537308203229297889080866857826582456218527688913916929) (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 + (700450443543820830221715202540371182112162302652651951364067472923493537308203229297889080866857826582456218527688913916929 : Int) * 1) * (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) = (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724 : Int) * 1 * 68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH1)) = N3.frac (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724) (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724 : Int) * 68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 = (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724 : Int) * 68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P01LogY ^ 2) * q11EdgeS005G023082P01LogH1)) = q11EdgeS005G023082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 0 5 q11EdgeS005G023082P01LogH1 q11EdgeS005G023082P01LogH0 q11EdgeS005G023082P01LogH1_exact hBridge32
theorem q11EdgeS005G023082P01LogP0_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P01LogP0 := by
  have hBridge1 : q11EdgeS005G023082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P01LogP1_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P01LogP1 := by
  have hBridge1 : q11EdgeS005G023082P01LogP1 = N3.frac (105815316271784808975049) (3510866335365231858977481) := by simp only [q11EdgeS005G023082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge10 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (105815316271784808975049 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1 * 3510866335365231858977481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogP0 * (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105815316271784808975049 : Int) * 3510866335365231858977481 = (105815316271784808975049 : Int) * 3510866335365231858977481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P01LogP0 * (q11EdgeS005G023082P01LogY ^ 2)) = q11EdgeS005G023082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 0 q11EdgeS005G023082P01LogP0 q11EdgeS005G023082P01LogP1 q11EdgeS005G023082P01LogP0_exact hBridge19
theorem q11EdgeS005G023082P01LogP2_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P01LogP2 := by
  have hBridge1 : q11EdgeS005G023082P01LogP2 = N3.frac (11196881157697846965255874490571875461904552401) (12326182424800892701440405442816416568534865105361) := by simp only [q11EdgeS005G023082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P01LogP1 = N3.frac (105815316271784808975049) (3510866335365231858977481) := by simp only [q11EdgeS005G023082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge10 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge9.trans hBridge8
  have hInt11 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12326182424800892701440405442816416568534865105361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105815316271784808975049 : Int) * (105815316271784808975049 : Int) * (12326182424800892701440405442816416568534865105361 : Int) = (11196881157697846965255874490571875461904552401 : Int) * 3510866335365231858977481 * 3510866335365231858977481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogP1 * (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (11196881157697846965255874490571875461904552401) (12326182424800892701440405442816416568534865105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12326182424800892701440405442816416568534865105361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12326182424800892701440405442816416568534865105361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11196881157697846965255874490571875461904552401 : Int) * 12326182424800892701440405442816416568534865105361 = (11196881157697846965255874490571875461904552401 : Int) * 12326182424800892701440405442816416568534865105361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P01LogP1 * (q11EdgeS005G023082P01LogY ^ 2)) = q11EdgeS005G023082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 1 q11EdgeS005G023082P01LogP1 q11EdgeS005G023082P01LogP2 q11EdgeS005G023082P01LogP1_exact hBridge19
theorem q11EdgeS005G023082P01LogP3_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P01LogP3 := by
  have hBridge1 : q11EdgeS005G023082P01LogP3 = N3.frac (1184801520959385715709426215473780527632026322921630401886295922042649) (43275578918804037784539909922117444470655099701055769725973392268791375641) := by simp only [q11EdgeS005G023082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P01LogP2 = N3.frac (11196881157697846965255874490571875461904552401) (12326182424800892701440405442816416568534865105361) := by simp only [q11EdgeS005G023082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge10 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge9.trans hBridge8
  have hInt11 : (12326182424800892701440405442816416568534865105361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43275578918804037784539909922117444470655099701055769725973392268791375641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11196881157697846965255874490571875461904552401 : Int) * (105815316271784808975049 : Int) * (43275578918804037784539909922117444470655099701055769725973392268791375641 : Int) = (1184801520959385715709426215473780527632026322921630401886295922042649 : Int) * 12326182424800892701440405442816416568534865105361 * 3510866335365231858977481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogP2 * (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (1184801520959385715709426215473780527632026322921630401886295922042649) (43275578918804037784539909922117444470655099701055769725973392268791375641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43275578918804037784539909922117444470655099701055769725973392268791375641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (43275578918804037784539909922117444470655099701055769725973392268791375641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1184801520959385715709426215473780527632026322921630401886295922042649 : Int) * 43275578918804037784539909922117444470655099701055769725973392268791375641 = (1184801520959385715709426215473780527632026322921630401886295922042649 : Int) * 43275578918804037784539909922117444470655099701055769725973392268791375641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P01LogP2 * (q11EdgeS005G023082P01LogY ^ 2)) = q11EdgeS005G023082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 2 q11EdgeS005G023082P01LogP2 q11EdgeS005G023082P01LogP3 q11EdgeS005G023082P01LogP2_exact hBridge19
theorem q11EdgeS005G023082P01LogP4_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P01LogP4 := by
  have hBridge1 : q11EdgeS005G023082P01LogP4 = N3.frac (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801) (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321) := by simp only [q11EdgeS005G023082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P01LogP3 = N3.frac (1184801520959385715709426215473780527632026322921630401886295922042649) (43275578918804037784539909922117444470655099701055769725973392268791375641) := by simp only [q11EdgeS005G023082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge10 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge9.trans hBridge8
  have hInt11 : (43275578918804037784539909922117444470655099701055769725973392268791375641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1184801520959385715709426215473780527632026322921630401886295922042649 : Int) * (105815316271784808975049 : Int) * (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 : Int) = (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801 : Int) * 43275578918804037784539909922117444470655099701055769725973392268791375641 * 3510866335365231858977481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogP3 * (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801) (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801 : Int) * 151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 = (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801 : Int) * 151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P01LogP3 * (q11EdgeS005G023082P01LogY ^ 2)) = q11EdgeS005G023082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 3 q11EdgeS005G023082P01LogP3 q11EdgeS005G023082P01LogP4 q11EdgeS005G023082P01LogP3_exact hBridge19
theorem q11EdgeS005G023082P01LogP5_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P01LogP5 := by
  have hBridge1 : q11EdgeS005G023082P01LogP5 = N3.frac (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249) (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401) := by simp only [q11EdgeS005G023082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P01LogP4 = N3.frac (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801) (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321) := by simp only [q11EdgeS005G023082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge10 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge9.trans hBridge8
  have hInt11 : (151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125370147659609077720973259920999246725497988788373562724086351022496846144459278768154864801 : Int) * (105815316271784808975049 : Int) * (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 : Int) = (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249 : Int) * 151934773169470414856650639224575812341932330165315736168044418871774019640733652723028833630940321 * 3510866335365231858977481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogP4 * (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249) (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249 : Int) * 533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 = (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249 : Int) * 533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P01LogP4 * (q11EdgeS005G023082P01LogY ^ 2)) = q11EdgeS005G023082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 4 q11EdgeS005G023082P01LogP4 q11EdgeS005G023082P01LogP5 q11EdgeS005G023082P01LogP4_exact hBridge19
theorem q11EdgeS005G023082P01LogP6_exact : (q11EdgeS005G023082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P01LogP6 := by
  have hBridge1 : q11EdgeS005G023082P01LogP6 = N3.frac (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201) (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881) := by simp only [q11EdgeS005G023082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P01LogP5 = N3.frac (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249) (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401) := by simp only [q11EdgeS005G023082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge10 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge9.trans hBridge8
  have hInt11 : (533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13266081825641896628353884974896636971540666493150699773379367892089046732406921720096330435985413863816375977350249 : Int) * (105815316271784808975049 : Int) * (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 : Int) = (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201 : Int) * 533422680292046348946706162616386151411940953508892868638481122501165741720625091599577196188786739284953702052351593911401 * 3510866335365231858977481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P01LogP5 * (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201) (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201 : Int) * 1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 = (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201 : Int) * 1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P01LogP5 * (q11EdgeS005G023082P01LogY ^ 2)) = q11EdgeS005G023082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01LogY ^ 2) 5 q11EdgeS005G023082P01LogP5 q11EdgeS005G023082P01LogP6 q11EdgeS005G023082P01LogP5_exact hBridge19
def q11EdgeS005G023082P01LogPositive : QI := ⟨((-192836005835 : Rat) / 549755813888), ((-192836005539 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082P01LogPositive_exact : logPos q11EdgeS005G023082P01LogArgument q11EdgeS005G023082P01LogK = q11EdgeS005G023082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P01LogArgument q11EdgeS005G023082P01LogK q11EdgeS005G023082P01LogDown q11EdgeS005G023082P01LogUp q11EdgeS005G023082P01LogY q11EdgeS005G023082P01LogH0 q11EdgeS005G023082P01LogP6 q11EdgeS005G023082P01LogPositive
    q11EdgeS005G023082P01LogDown_exact q11EdgeS005G023082P01LogUp_exact q11EdgeS005G023082P01LogY_exact q11EdgeS005G023082P01LogH0_exact q11EdgeS005G023082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P01LogDown = N3.frac (774218965283) (1099511627776) := by simp only [q11EdgeS005G023082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P01LogUp = N3.frac (193554741321) (274877906944) := by simp only [q11EdgeS005G023082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P01LogY = N3.frac (-325292662493) (1873730593059) := by simp only [q11EdgeS005G023082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P01LogH0 = N3.frac (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724) (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795) := by simp only [q11EdgeS005G023082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P01LogP6 = N3.frac (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201) (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881) := by simp only [q11EdgeS005G023082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (774218965283 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1873730593059 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-325292662493 : Int) * 1 < (0 : Int) * 1873730593059 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P01LogY) = N3.frac (325292662493) (1873730593059) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-325292662493) (1873730593059))
  have hInt18 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-325292662493 : Int) * (69156361081023102278382339404976593946644584669627236759969144860573097058121756651243629258427822701484847981912810132546724 : Int) * (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) = (-22496056824373288636577645662074825619250563730763214635480845892224230003883331790853271801078181605834954144533775914999712084684822932 : Int) * 1873730593059 * 68455910637479281448160624202436222764532422366974584808605077387649603520813553421945740177560964874902391763385121218629795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0) = N3.frac (-22496056824373288636577645662074825619250563730763214635480845892224230003883331790853271801078181605834954144533775914999712084684822932) (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-22496056824373288636577645662074825619250563730763214635480845892224230003883331790853271801078181605834954144533775914999712084684822932 : Int) * (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) = (-44992113648746577273155291324149651238501127461526429270961691784448460007766663581706543602156363211669908289067551829999424169369645864 : Int) * 1 * 128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) = N3.frac (-44992113648746577273155291324149651238501127461526429270961691784448460007766663581706543602156363211669908289067551829999424169369645864) (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3509077180659008256450055009669944620265154960794474622027274270833093144886157986013331532841069380659364016938595976696851237340965031604103703536164453924979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (325292662493 : Int) * (1403754644067673709398053068349653358017053121867225621638017777835308057174971431283032280478261864697569683073139135373927353556574937201 : Int) * (3509077180659008256450055009669944620265154960794474622027274270833093144886157986013331532841069380659364016938595976696851237340965031604103703536164453924979 : Int) = (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * 1873730593059 * 1872775730757636451920467981069377250319604352548252365129060675634962301660885146371380887842053773990273341431838301394683359134692162981168160881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) = N3.frac (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093) (3509077180659008256450055009669944620265154960794474622027274270833093144886157986013331532841069380659364016938595976696851237340965031604103703536164453924979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1873730593059 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-325292662493 : Int) * (-325292662493 : Int) * (3510866335365231858977481 : Int) = (105815316271784808975049 : Int) * 1873730593059 * 1873730593059 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) = N3.frac (105815316271784808975049) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P01LogY ^ 2) = (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogY) := pow_two q11EdgeS005G023082P01LogY
  have hBridge39 : (q11EdgeS005G023082P01LogY ^ 2) = N3.frac (105815316271784808975049) (3510866335365231858977481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3510866335365231858977481 - (105815316271784808975049 : Int) * 1) * (3510866335365231858977481 : Int) = (3405051019093447050002432 : Int) * 1 * 3510866335365231858977481 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2)) = N3.frac (3405051019093447050002432) (3510866335365231858977481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3509077180659008256450055009669944620265154960794474622027274270833093144886157986013331532841069380659364016938595976696851237340965031604103703536164453924979 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3510866335365231858977481 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3403315788391447467007167869476831427760390711405136469351833074518269150692941938701384653025831894884926952234906955086540871226799077380586368891547117682688 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3405051019093447050002432 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * 3510866335365231858977481 * (3403315788391447467007167869476831427760390711405136469351833074518269150692941938701384653025831894884926952234906955086540871226799077380586368891547117682688 : Int) = (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * 3509077180659008256450055009669944620265154960794474622027274270833093144886157986013331532841069380659364016938595976696851237340965031604103703536164453924979 * (3405051019093447050002432 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))) = N3.frac (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093) (3403315788391447467007167869476831427760390711405136469351833074518269150692941938701384653025831894884926952234906955086540871226799077380586368891547117682688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3403315788391447467007167869476831427760390711405136469351833074518269150692941938701384653025831894884926952234906955086540871226799077380586368891547117682688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * (1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 : Int) = (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * 1 * 3403315788391447467007167869476831427760390711405136469351833074518269150692941938701384653025831894884926952234906955086540871226799077380586368891547117682688 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2)))) = N3.frac (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093) (1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G023082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G023082P01LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((193554741321 : Int) * 1099511627776 - (774218965283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P01LogUp - q11EdgeS005G023082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (774218965283 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (774218965283 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (774218965283 : Int) = (1 : Int) * 1099511627776 * (774218965283 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P01LogUp - q11EdgeS005G023082P01LogDown) / q11EdgeS005G023082P01LogDown) = N3.frac (1) (774218965283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-44992113648746577273155291324149651238501127461526429270961691784448460007766663581706543602156363211669908289067551829999424169369645864 : Int) * 1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 - (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * 128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905) * (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) = (-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677 : Int) * 128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 * 1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) = N3.frac (-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677) (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677 : Int) * 1 + (0 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) * (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) = (-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogK : Rat) * L2.lo)) = N3.frac (-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677) (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-44992113648746577273155291324149651238501127461526429270961691784448460007766663581706543602156363211669908289067551829999424169369645864 : Int) * 1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 + (456631085655687128602870238953966850302985356910007422097777834822914719981301528843268561571239349376339366433259623797220787972379614227987563102093 : Int) * 128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905) * (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) = (-229800663470446113988414241586952138653043115279530477618574948154842948801197156370661821154764985008641845499447648969129362673349848450522630193897900473806067 : Int) * 128267934037157960780687182751522452553211172272505165329007883660079282047140193903467570608620030679179126263545159982399810584717592905 * 1701657894195723733503583934738415713880195355702568234675916537259134575346470969350692326512915947442463476117453477543270435613399538690293184445773558841344 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) = N3.frac (-229800663470446113988414241586952138653043115279530477618574948154842948801197156370661821154764985008641845499447648969129362673349848450522630193897900473806067) (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (774218965283 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-229800663470446113988414241586952138653043115279530477618574948154842948801197156370661821154764985008641845499447648969129362673349848450522630193897900473806067 : Int) * 774218965283 + (1 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) * (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) = (-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 * 774218965283 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogUp - q11EdgeS005G023082P01LogDown) / q11EdgeS005G023082P01LogDown)) = N3.frac (-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387) (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387 : Int) * 1 + (0 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) * (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Int) = (-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogUp - q11EdgeS005G023082P01LogDown) / q11EdgeS005G023082P01LogDown)) + ((q11EdgeS005G023082P01LogK : Rat) * L2.hi)) = N3.frac (-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387) (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Nat) := by decide +kernel
  have hInt114 : (-385672011670 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 ≤ (-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-229800663822052049943293330611162222647597590012829202439280663170131881614841490756263998364081777418496144519228961122739272997209855189254933149448324062417677 : Int) * 1099511627776 < ((-385672011670 : Int)+1) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogK : Rat) * L2.lo))) = N3.frac (-385672011670) 1099511627776 := root129_rdn_cert (-385672011670 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 : Nat) := by decide +kernel
  have hInt118 : ((-385672011078 : Int)-1) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 < (-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-229800663469599921478746280718591277860737199025436519958887680286561356060671772746224633985778117608817573349752789169432290843625439943041608704352454122630387 : Int) * 1099511627776 ≤ (-385672011078 : Int) * 655138289265353637398879814874290049843875211945488770350227866844766811508391323200016545707472639765348438305219588854159117711158822395762876011622820153917440 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogUp - q11EdgeS005G023082P01LogDown) / q11EdgeS005G023082P01LogDown)) + ((q11EdgeS005G023082P01LogK : Rat) * L2.hi))) = N3.frac (-385672011078) 1099511627776 := root129_rup_cert (-385672011078 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P01LogPositive.lo = N3.frac (-192836005835) (549755813888) := by simp only [q11EdgeS005G023082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P01LogPositive.hi = N3.frac (-192836005539) (549755813888) := by simp only [q11EdgeS005G023082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-385672011670 : Int) * 549755813888 = (-192836005835 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogK : Rat) * L2.lo))) = q11EdgeS005G023082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-385672011078 : Int) * 549755813888 = (-192836005539 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P01LogY * q11EdgeS005G023082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P01LogY) * q11EdgeS005G023082P01LogP6) / ((1 : Rat) - (q11EdgeS005G023082P01LogY ^ 2))))) + ((q11EdgeS005G023082P01LogUp - q11EdgeS005G023082P01LogDown) / q11EdgeS005G023082P01LogDown)) + ((q11EdgeS005G023082P01LogK : Rat) * L2.hi))) = q11EdgeS005G023082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P01LogValue : QI := ⟨((-192836005835 : Rat) / 549755813888), ((-192836005539 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082P01LogValue_exact : logI q11EdgeS005G023082P01LogArgument = q11EdgeS005G023082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P01LogArgument q11EdgeS005G023082P01LogK q11EdgeS005G023082P01LogPositive q11EdgeS005G023082P01LogValue q11EdgeS005G023082P01LogK_exact q11EdgeS005G023082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P01LogArgument = N3.frac (182639287980796620339352851185140938636258289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259376261533722188311573965313257295506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259376261533722188311573965313257295506250000 < (182639287980796620339352851185140938636258289 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P01LogPositive.lo = N3.frac (-192836005835) (549755813888) := by simp only [q11EdgeS005G023082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P01LogPositive.hi = N3.frac (-192836005539) (549755813888) := by simp only [q11EdgeS005G023082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P01LogValue.lo = N3.frac (-192836005835) (549755813888) := by simp only [q11EdgeS005G023082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P01LogValue.hi = N3.frac (-192836005539) (549755813888) := by simp only [q11EdgeS005G023082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-192836005835 : Int) * 549755813888 = (-192836005835 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P01LogPositive.lo = q11EdgeS005G023082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-192836005539 : Int) * 549755813888 = (-192836005539 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P01LogPositive.hi = q11EdgeS005G023082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P01AtanMagnitude : Rat := ((2066931383844449037017 : Rat) / 13355413982175000000000)
def q11EdgeS005G023082P01AtanReduced : Rat := ((2066931383844449037017 : Rat) / 13355413982175000000000)
def q11EdgeS005G023082P01AtanRatio : Rat := ((-5087688446797203851932 : Rat) / 55488587312544449037017)
def q11EdgeS005G023082P01AtanDown : Rat := ((-100813029791 : Rat) / 1099511627776)
def q11EdgeS005G023082P01AtanUp : Rat := ((-50406514895 : Rat) / 549755813888)
def q11EdgeS005G023082P01AtanIndex : Nat := 1
theorem q11EdgeS005G023082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P01AtanArgument = q11EdgeS005G023082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P01AtanArgument = N3.frac (-2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2066931383844449037017 : Int) * 1 < (0 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P01AtanArgument) = N3.frac (2066931383844449037017) (13355413982175000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2066931383844449037017) (13355413982175000000000))
  have hBridge8 : q11EdgeS005G023082P01AtanMagnitude = N3.frac (2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2066931383844449037017 : Int) * 13355413982175000000000 = (2066931383844449037017 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P01AtanArgument) = q11EdgeS005G023082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P01AtanMagnitude = q11EdgeS005G023082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P01AtanMagnitude = N3.frac (2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2066931383844449037017 : Int) * 1 ≤ (1 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P01AtanReduced = N3.frac (2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2066931383844449037017 : Int) * 13355413982175000000000 = (2066931383844449037017 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P01AtanMagnitude = q11EdgeS005G023082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P01AtanIndex_exact : atIdx q11EdgeS005G023082P01AtanReduced = q11EdgeS005G023082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P01AtanReduced = N3.frac (2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 13355413982175000000000 ≤ (2066931383844449037017 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2066931383844449037017 : Int) * 8 < (3 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G023082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G023082P01AtanIndex]
theorem q11EdgeS005G023082P01AtanRatio_exact : (q11EdgeS005G023082P01AtanReduced - (q11EdgeS005G023082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P01AtanReduced * ((q11EdgeS005G023082P01AtanIndex : Rat) / 4)) = q11EdgeS005G023082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P01AtanReduced = N3.frac (2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G023082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G023082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2066931383844449037017 : Int) * 4 - (1 : Int) * 13355413982175000000000) * (13355413982175000000000 : Int) = (-1271922111699300962983 : Int) * 13355413982175000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P01AtanReduced - ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1271922111699300962983) (13355413982175000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2066931383844449037017 : Int) * (1 : Int) * (53421655928700000000000 : Int) = (2066931383844449037017 : Int) * 13355413982175000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P01AtanReduced * ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2066931383844449037017) (53421655928700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 53421655928700000000000 + (2066931383844449037017 : Int) * 1) * (53421655928700000000000 : Int) = (55488587312544449037017 : Int) * 1 * 53421655928700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P01AtanReduced * ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55488587312544449037017) (53421655928700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55488587312544449037017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55488587312544449037017 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1271922111699300962983 : Int) * 53421655928700000000000 * (55488587312544449037017 : Int) = (-5087688446797203851932 : Int) * 13355413982175000000000 * (55488587312544449037017 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P01AtanReduced - ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P01AtanReduced * ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5087688446797203851932) (55488587312544449037017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P01AtanRatio = N3.frac (-5087688446797203851932) (55488587312544449037017) := by simp only [q11EdgeS005G023082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (55488587312544449037017 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (55488587312544449037017 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5087688446797203851932 : Int) * 55488587312544449037017 = (-5087688446797203851932 : Int) * 55488587312544449037017 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P01AtanReduced - ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P01AtanReduced * ((q11EdgeS005G023082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P01AtanDown_exact : rdn q11EdgeS005G023082P01AtanRatio = q11EdgeS005G023082P01AtanDown := by
  have hBridge1 : q11EdgeS005G023082P01AtanRatio = N3.frac (-5087688446797203851932) (55488587312544449037017) := by simp only [q11EdgeS005G023082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55488587312544449037017 : Nat) := by decide +kernel
  have hInt3 : (-100813029791 : Int) * 55488587312544449037017 ≤ (-5087688446797203851932 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5087688446797203851932 : Int) * 1099511627776 < ((-100813029791 : Int)+1) * 55488587312544449037017 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P01AtanRatio) = N3.frac (-100813029791) 1099511627776 := root129_rdn_cert (-100813029791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-100813029791 : Int) * 1099511627776 = (-100813029791 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P01AtanRatio) = q11EdgeS005G023082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P01AtanUp_exact : rup q11EdgeS005G023082P01AtanRatio = q11EdgeS005G023082P01AtanUp := by
  have hBridge1 : q11EdgeS005G023082P01AtanRatio = N3.frac (-5087688446797203851932) (55488587312544449037017) := by simp only [q11EdgeS005G023082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55488587312544449037017 : Nat) := by decide +kernel
  have hInt3 : ((-100813029790 : Int)-1) * 55488587312544449037017 < (-5087688446797203851932 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5087688446797203851932 : Int) * 1099511627776 ≤ (-100813029790 : Int) * 55488587312544449037017 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P01AtanRatio) = N3.frac (-100813029790) 1099511627776 := root129_rup_cert (-100813029790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P01AtanUp = N3.frac (-50406514895) (549755813888) := by simp only [q11EdgeS005G023082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-100813029790 : Int) * 549755813888 = (-50406514895 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P01AtanRatio) = q11EdgeS005G023082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P01AtanH0 : Rat := ((8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G023082P01AtanH1 : Rat := ((2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G023082P01AtanH2 : Rat := ((1217120213562060442521471555590792141654904079066689256927297064410042239493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G023082P01AtanH3 : Rat := ((143749098530379667871200176821300119661832569982655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G023082P01AtanH4 : Rat := ((13206714612980151440234807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P01AtanP1 : Rat := ((10163266975641053503681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082P01AtanP2 : Rat := ((103291995618156046431749246064531685880549761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082P01AtanP3 : Rat := ((1049784127914065752789585136990471374178163418673611116939517170241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082P01AtanP4 : Rat := ((10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082P01AtanP5 : Rat := ((108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082P01AtanP6 : Rat := ((1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082P01AtanH6_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 6 0 = q11EdgeS005G023082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P01AtanH5_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 5 1 = q11EdgeS005G023082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10163266975641053503681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH6)) = q11EdgeS005G023082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P01AtanDown ^ 2) 5 0 q11EdgeS005G023082P01AtanH6 q11EdgeS005G023082P01AtanH5 q11EdgeS005G023082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db5f0af8ba53ab1e : q11EdgeS005G023082P01AtanH4 = N3.frac (13206714612980151440234807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanH4_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 4 2 = q11EdgeS005G023082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH4 = N3.frac (13206714612980151440234807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db5f0af8ba53ab1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10163266975641053503681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10163266975641053503681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH5) = N3.frac (-10163266975641053503681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10163266975641053503681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206714612980151440234807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH5)) = N3.frac (13206714612980151440234807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206714612980151440234807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206714612980151440234807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH5)) = q11EdgeS005G023082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P01AtanDown ^ 2) 4 1 q11EdgeS005G023082P01AtanH5 q11EdgeS005G023082P01AtanH4 q11EdgeS005G023082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fc65e9d0edf0aba5 : q11EdgeS005G023082P01AtanH3 = N3.frac (143749098530379667871200176821300119661832569982655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanH3_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 3 3 = q11EdgeS005G023082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH3 = N3.frac (143749098530379667871200176821300119661832569982655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc65e9d0edf0aba5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P01AtanH4 = N3.frac (13206714612980151440234807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db5f0af8ba53ab1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10163266975641053503681 : Int) * (13206714612980151440234807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-134223366482817290137803088230271326300678824567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH4) = N3.frac (-134223366482817290137803088230271326300678824567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-134223366482817290137803088230271326300678824567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143749098530379667871200176821300119661832569982655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH4)) = N3.frac (143749098530379667871200176821300119661832569982655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143749098530379667871200176821300119661832569982655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143749098530379667871200176821300119661832569982655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH4)) = q11EdgeS005G023082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P01AtanDown ^ 2) 3 2 q11EdgeS005G023082P01AtanH4 q11EdgeS005G023082P01AtanH3 q11EdgeS005G023082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd1b837804fba394 : q11EdgeS005G023082P01AtanH2 = N3.frac (1217120213562060442521471555590792141654904079066689256927297064410042239493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanH2_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 2 4 = q11EdgeS005G023082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH2 = N3.frac (1217120213562060442521471555590792141654904079066689256927297064410042239493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd1b837804fba394
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P01AtanH3 = N3.frac (143749098530379667871200176821300119661832569982655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc65e9d0edf0aba5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10163266975641053503681 : Int) * (143749098530379667871200176821300119661832569982655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1460960465871979575950722484810077962708452293622936210195206617148653055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH3) = N3.frac (-1460960465871979575950722484810077962708452293622936210195206617148653055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1460960465871979575950722484810077962708452293622936210195206617148653055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217120213562060442521471555590792141654904079066689256927297064410042239493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH3)) = N3.frac (1217120213562060442521471555590792141654904079066689256927297064410042239493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217120213562060442521471555590792141654904079066689256927297064410042239493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217120213562060442521471555590792141654904079066689256927297064410042239493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH3)) = q11EdgeS005G023082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P01AtanDown ^ 2) 2 3 q11EdgeS005G023082P01AtanH3 q11EdgeS005G023082P01AtanH2 q11EdgeS005G023082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7250994ea5c0c9a6 : q11EdgeS005G023082P01AtanH1 = N3.frac (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanH1_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 1 5 = q11EdgeS005G023082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH1 = N3.frac (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7250994ea5c0c9a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P01AtanH2 = N3.frac (1217120213562060442521471555590792141654904079066689256927297064410042239493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd1b837804fba394
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10163266975641053503681 : Int) * (1217120213562060442521471555590792141654904079066689256927297064410042239493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12369917671880475185737283409349657042154267139881349672998168027343156334423411150543191359073733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH2) = N3.frac (-12369917671880475185737283409349657042154267139881349672998168027343156334423411150543191359073733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12369917671880475185737283409349657042154267139881349672998168027343156334423411150543191359073733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH2)) = N3.frac (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH2)) = q11EdgeS005G023082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P01AtanDown ^ 2) 1 4 q11EdgeS005G023082P01AtanH2 q11EdgeS005G023082P01AtanH1 q11EdgeS005G023082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_39fb255d72e90907 : q11EdgeS005G023082P01AtanH0 = N3.frac (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanH0_exact : hsum (-q11EdgeS005G023082P01AtanDown ^ 2) 0 6 = q11EdgeS005G023082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge8 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (-10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P01AtanH0 = N3.frac (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39fb255d72e90907
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P01AtanH1 = N3.frac (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7250994ea5c0c9a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10163266975641053503681 : Int) * (2454695108816770669980512787216483035323969456182052599615834889007320626942216424125978019052671547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24947721734705107576337173896125369698794006477152693080194645438874857491244266056581595004831678826391767192687648464507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH1) = N3.frac (-24947721734705107576337173896125369698794006477152693080194645438874857491244266056581595004831678826391767192687648464507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24947721734705107576337173896125369698794006477152693080194645438874857491244266056581595004831678826391767192687648464507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH1)) = N3.frac (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P01AtanDown ^ 2)) * q11EdgeS005G023082P01AtanH1)) = q11EdgeS005G023082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P01AtanDown ^ 2) 0 5 q11EdgeS005G023082P01AtanH1 q11EdgeS005G023082P01AtanH0 q11EdgeS005G023082P01AtanH1_exact hBridge33
theorem q11EdgeS005G023082P01AtanP0_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e09feb737c4ba464 : q11EdgeS005G023082P01AtanP1 = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanP1_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP1 = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e09feb737c4ba464
  have hBridge2 : q11EdgeS005G023082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge10 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10163266975641053503681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P01AtanP0 * (q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10163266975641053503681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10163266975641053503681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P01AtanP0 * (q11EdgeS005G023082P01AtanDown ^ 2)) = q11EdgeS005G023082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01AtanDown ^ 2) 0 q11EdgeS005G023082P01AtanP0 q11EdgeS005G023082P01AtanP1 q11EdgeS005G023082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a2f70caf6b2391e : q11EdgeS005G023082P01AtanP2 = N3.frac (103291995618156046431749246064531685880549761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanP2_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP2 = N3.frac (103291995618156046431749246064531685880549761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a2f70caf6b2391e
  have hBridge2 : q11EdgeS005G023082P01AtanP1 = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e09feb737c4ba464
  have hBridge3 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge10 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10163266975641053503681 : Int) * (10163266975641053503681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (103291995618156046431749246064531685880549761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P01AtanP1 * (q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (103291995618156046431749246064531685880549761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103291995618156046431749246064531685880549761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (103291995618156046431749246064531685880549761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P01AtanP1 * (q11EdgeS005G023082P01AtanDown ^ 2)) = q11EdgeS005G023082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01AtanDown ^ 2) 1 q11EdgeS005G023082P01AtanP1 q11EdgeS005G023082P01AtanP2 q11EdgeS005G023082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3bb065259707e1f0 : q11EdgeS005G023082P01AtanP3 = N3.frac (1049784127914065752789585136990471374178163418673611116939517170241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanP3_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP3 = N3.frac (1049784127914065752789585136990471374178163418673611116939517170241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bb065259707e1f0
  have hBridge2 : q11EdgeS005G023082P01AtanP2 = N3.frac (103291995618156046431749246064531685880549761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a2f70caf6b2391e
  have hBridge3 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge10 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103291995618156046431749246064531685880549761 : Int) * (10163266975641053503681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1049784127914065752789585136990471374178163418673611116939517170241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P01AtanP2 * (q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (1049784127914065752789585136990471374178163418673611116939517170241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1049784127914065752789585136990471374178163418673611116939517170241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1049784127914065752789585136990471374178163418673611116939517170241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P01AtanP2 * (q11EdgeS005G023082P01AtanDown ^ 2)) = q11EdgeS005G023082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01AtanDown ^ 2) 2 q11EdgeS005G023082P01AtanP2 q11EdgeS005G023082P01AtanP3 q11EdgeS005G023082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d092fd053f2bb80 : q11EdgeS005G023082P01AtanP4 = N3.frac (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanP4_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP4 = N3.frac (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d092fd053f2bb80
  have hBridge2 : q11EdgeS005G023082P01AtanP3 = N3.frac (1049784127914065752789585136990471374178163418673611116939517170241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bb065259707e1f0
  have hBridge3 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge10 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1049784127914065752789585136990471374178163418673611116939517170241 : Int) * (10163266975641053503681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P01AtanP3 * (q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P01AtanP3 * (q11EdgeS005G023082P01AtanDown ^ 2)) = q11EdgeS005G023082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01AtanDown ^ 2) 3 q11EdgeS005G023082P01AtanP3 q11EdgeS005G023082P01AtanP4 q11EdgeS005G023082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83fba22b6ead3c17 : q11EdgeS005G023082P01AtanP5 = N3.frac (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanP5_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP5 = N3.frac (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83fba22b6ead3c17
  have hBridge2 : q11EdgeS005G023082P01AtanP4 = N3.frac (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d092fd053f2bb80
  have hBridge3 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge10 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10669236358781167896612919671633682958501980069487256580246761237046357382722451597157121 : Int) * (10163266975641053503681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P01AtanP4 * (q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P01AtanP4 * (q11EdgeS005G023082P01AtanDown ^ 2)) = q11EdgeS005G023082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01AtanDown ^ 2) 4 q11EdgeS005G023082P01AtanP4 q11EdgeS005G023082P01AtanP5 q11EdgeS005G023082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2e1948c36ca26de : q11EdgeS005G023082P01AtanP6 = N3.frac (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanP6_exact : (q11EdgeS005G023082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P01AtanP6 = N3.frac (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2e1948c36ca26de
  have hBridge2 : q11EdgeS005G023082P01AtanP5 = N3.frac (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83fba22b6ead3c17
  have hBridge3 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813029791 : Int) * (-100813029791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163266975641053503681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P01AtanDown ^ 2) = (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanDown) := pow_two q11EdgeS005G023082P01AtanDown
  have hBridge10 : (q11EdgeS005G023082P01AtanDown ^ 2) = N3.frac (10163266975641053503681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108434297540509446284973683307927283637915250002049676036094183503131199158431753084435680396118481796108862401 : Int) * (10163266975641053503681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P01AtanP5 * (q11EdgeS005G023082P01AtanDown ^ 2)) = N3.frac (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P01AtanP5 * (q11EdgeS005G023082P01AtanDown ^ 2)) = q11EdgeS005G023082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P01AtanDown ^ 2) 5 q11EdgeS005G023082P01AtanP5 q11EdgeS005G023082P01AtanP6 q11EdgeS005G023082P01AtanP5_exact hBridge19
def q11EdgeS005G023082P01AtanSeries : QI := ⟨((-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079 : Rat) / (45045 * 2 ^ 520)), ((-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G023082P01AtanShifted : QI := ⟨((2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082P01AtanPositive : QI := ⟨((2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082P01AtanValue : QI := ⟨((-84412474651 : Rat) / 549755813888), ((-42206237325 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4cef3d2baf5613b5 : q11EdgeS005G023082P01AtanSeries.lo = N3.frac (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1c3b32d2a2983d5 : q11EdgeS005G023082P01AtanSeries.hi = N3.frac (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanSeries_exact : atser q11EdgeS005G023082P01AtanRatio = q11EdgeS005G023082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P01AtanRatio q11EdgeS005G023082P01AtanDown q11EdgeS005G023082P01AtanUp q11EdgeS005G023082P01AtanH0 q11EdgeS005G023082P01AtanP6 q11EdgeS005G023082P01AtanSeries
    q11EdgeS005G023082P01AtanDown_exact q11EdgeS005G023082P01AtanUp_exact q11EdgeS005G023082P01AtanH0_exact q11EdgeS005G023082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P01AtanDown = N3.frac (-100813029791) (1099511627776) := by simp only [q11EdgeS005G023082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P01AtanUp = N3.frac (-50406514895) (549755813888) := by simp only [q11EdgeS005G023082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P01AtanH0 = N3.frac (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39fb255d72e90907
  have hBridge7 : q11EdgeS005G023082P01AtanP6 = N3.frac (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2e1948c36ca26de
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-100813029791 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-100813029791 : Int) * (8922548105836433155581422757094310774853636565676106778878040024974469152797110473335139554110845907099012723692882416083333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-899509108005318956686810110337114108741931956760192280755928898593441542715345629127053534995719164948583188100338606547269107267573403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanH0) = N3.frac (-899509108005318956686810110337114108741931956760192280755928898593441542715345629127053534995719164948583188100338606547269107267573403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G023082P01AtanDown) = N3.frac (100813029791) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-100813029791) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (100813029791 : Int) * (1102046715220295566461141095878225766366108409372758789555439910441312285652224434569135211009626455772152763453096511089656175998081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) = N3.frac (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) / (13 : Rat)) = N3.frac (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-899509108005318956686810110337114108741931956760192280755928898593441542715345629127053534995719164948583188100338606547269107267573403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanH0) - (((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) / (13 : Rat))) = N3.frac (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-899509108005318956686810110337114108741931956760192280755928898593441542715345629127053534995719164948583188100338606547269107267573403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (111100668332577350069472237742625961492890292886831555475309663337430387410592003787636358276620543073539780450199994603679669942841679011831071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14136717213399619854100954711786457725583042351938953887904179913842870339545683465418067235081461442165704389374985325116598505268996967925979302514809492019049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanH0) + (((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) / (13 : Rat))) = N3.frac (-14136717213399619854100954711786457725583042351938953887904179913842870339545683465418067235081461442165704389374985325116598505268996967925979302514809492019049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-50406514895 : Int) * 1099511627776 - (-100813029791 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G023082P01AtanUp - q11EdgeS005G023082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14136717213399619854100954711786457725583042351938953887904179913842870339545683465418067235081461442165704389374985325116598505268996967925979302514809492019049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanH0) + (((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P01AtanUp - q11EdgeS005G023082P01AtanDown)) = N3.frac (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G023082P01AtanSeries.lo = N3.frac (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cef3d2baf5613b5
  have hBridge53 : q11EdgeS005G023082P01AtanSeries.hi = N3.frac (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1c3b32d2a2983d5
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanH0) - (((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) / (13 : Rat))) = q11EdgeS005G023082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G023082P01AtanDown * q11EdgeS005G023082P01AtanH0) + (((-q11EdgeS005G023082P01AtanDown) * q11EdgeS005G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P01AtanUp - q11EdgeS005G023082P01AtanDown)) = q11EdgeS005G023082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ad31952e201a6f23 : q11EdgeS005G023082P01AtanShifted.lo = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d476aa915157aea : q11EdgeS005G023082P01AtanShifted.hi = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanShifted_exact : atanS q11EdgeS005G023082P01AtanReduced = q11EdgeS005G023082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P01AtanReduced q11EdgeS005G023082P01AtanRatio q11EdgeS005G023082P01AtanIndex q11EdgeS005G023082P01AtanSeries q11EdgeS005G023082P01AtanShifted
    q11EdgeS005G023082P01AtanIndex_exact q11EdgeS005G023082P01AtanRatio_exact q11EdgeS005G023082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P01AtanSeries.lo = N3.frac (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cef3d2baf5613b5
  have hBridge9 : q11EdgeS005G023082P01AtanSeries.hi = N3.frac (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1c3b32d2a2983d5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14136717213400389781732499472822439168190598749852099617633885656522314235512611858002822637667709762128561369738484955795118391231600468038683195350361481341079 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G023082P01AtanSeries.lo) = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14136717213259000690651970841723873678367009175696508284567836288352419614299358595442930892723142253753209393534090921004234743940671513861505761703187651041129 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G023082P01AtanSeries.hi) = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P01AtanShifted.lo = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad31952e201a6f23
  have hBridge21 : q11EdgeS005G023082P01AtanShifted.hi = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d476aa915157aea
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G023082P01AtanSeries.lo) = q11EdgeS005G023082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G023082P01AtanSeries.hi) = q11EdgeS005G023082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_514cc6d24f12edf9 : q11EdgeS005G023082P01AtanPositive.lo = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48b216594b31a81d : q11EdgeS005G023082P01AtanPositive.hi = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P01AtanPositive_exact : atanP q11EdgeS005G023082P01AtanMagnitude = q11EdgeS005G023082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P01AtanMagnitude q11EdgeS005G023082P01AtanReduced q11EdgeS005G023082P01AtanShifted q11EdgeS005G023082P01AtanPositive
    q11EdgeS005G023082P01AtanReduced_exact q11EdgeS005G023082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P01AtanMagnitude = N3.frac (2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2066931383844449037017 : Int) * 1 ≤ (1 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P01AtanShifted.lo = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad31952e201a6f23
  have hBridge10 : q11EdgeS005G023082P01AtanShifted.hi = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d476aa915157aea
  have hBridge11 : q11EdgeS005G023082P01AtanPositive.lo = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_514cc6d24f12edf9
  have hBridge12 : q11EdgeS005G023082P01AtanPositive.hi = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b216594b31a81d
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P01AtanShifted.lo = q11EdgeS005G023082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P01AtanShifted.hi = q11EdgeS005G023082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P01AtanValue_exact : atanI q11EdgeS005G023082P01AtanArgument = q11EdgeS005G023082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P01AtanArgument q11EdgeS005G023082P01AtanMagnitude q11EdgeS005G023082P01AtanPositive q11EdgeS005G023082P01AtanValue
    q11EdgeS005G023082P01AtanMagnitude_exact q11EdgeS005G023082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P01AtanArgument = N3.frac (-2066931383844449037017) (13355413982175000000000) := by simp only [q11EdgeS005G023082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2066931383844449037017 : Int) * 1 < (0 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P01AtanPositive.lo = N3.frac (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_514cc6d24f12edf9
  have hBridge10 : q11EdgeS005G023082P01AtanPositive.hi = N3.frac (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b216594b31a81d
  have hBridge11 : (-q11EdgeS005G023082P01AtanPositive.hi) = N3.frac (-2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-168824949302 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13528546919544836177375230894641024410049576921082918332143292628125737768622869438303449946555066158418933975360938778546266241874268693619542985041705560072393453416210235392 rfl
  have hInt14 : (-2264025033954175476968463833787176184055560540966377461228118971576797688058724052390510890889445272521245906300333320270917987660264176724329728254485852493199170952655191783 : Int) * 1099511627776 < ((-168824949302 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1216441073723334876099182094718895971110287175318067012084193339463296917281987094168240184326969117467235093291655561314752890236672059389175367484638631927606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P01AtanPositive.hi)) = N3.frac (-168824949302) 1099511627776 := root129_rdn_cert (-168824949302 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P01AtanPositive.lo) = N3.frac (-2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-168824949300 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13609279715586875612213483581199243292461455044034192286752922451951293949846153351946789160855728295470595034847815559976470810624115022127877777294020658683924862352937189375 rfl
  have hInt19 : (-2264025033940691562460621441657359289101360817183817809801999064077021819320604271937887090836734269671360664294223199953474525323003147535462198042405748950824808283247034649 : Int) * 1099511627776 ≤ (-168824949300 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1135708277681295441260929408160677088698409052366793057474563515637740736058703180524900970026306980415574033804778779884548321486825730880840575232323533316075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P01AtanPositive.lo)) = N3.frac (-168824949300) 1099511627776 := root129_rup_cert (-168824949300 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P01AtanValue.lo = N3.frac (-84412474651) (549755813888) := by simp only [q11EdgeS005G023082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P01AtanValue.hi = N3.frac (-42206237325) (274877906944) := by simp only [q11EdgeS005G023082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-168824949302 : Int) * 549755813888 = (-84412474651 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P01AtanPositive.hi)) = q11EdgeS005G023082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-168824949300 : Int) * 274877906944 = (-42206237325 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P01AtanPositive.lo)) = q11EdgeS005G023082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P01 : EV := ⟨⟨((12929605391 : Rat) / 549755813888), ((25859210823 : Rat) / 1099511627776)⟩, ⟨((-192836005835 : Rat) / 1099511627776), ((-192836005539 : Rat) / 1099511627776)⟩, ⟨((-84412474651 : Rat) / 549755813888), ((-42206237325 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G023082P01AtU_exact : edge q11EdgeS005G023082P01U q11EdgeS005G023082Y = q11EdgeS005G023082P01 := by
  refine q11Edge082_exact q11EdgeS005G023082P01U q11EdgeS005G023082Y q11EdgeS005G023082P01LogArgument q11EdgeS005G023082P01AtanArgument q11EdgeS005G023082P01LogValue q11EdgeS005G023082P01AtanValue q11EdgeS005G023082P01
    q11EdgeS005G023082P01LogArgument_exact q11EdgeS005G023082P01AtanArgument_exact q11EdgeS005G023082P01LogValue_exact q11EdgeS005G023082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P01U = N3.frac (-2066931383844449037017) (16105162573961251022500) := by simp only [q11EdgeS005G023082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (16105162573961251022500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2066931383844449037017 : Int) * 1 < (0 : Int) * 16105162573961251022500 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P01LogValue.lo = N3.frac (-192836005835) (549755813888) := by simp only [q11EdgeS005G023082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P01LogValue.hi = N3.frac (-192836005539) (549755813888) := by simp only [q11EdgeS005G023082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-192836005835 : Int) * (1099511627776 : Int) = (-192836005835 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) = N3.frac (-192836005835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-192836005539 : Int) * (1099511627776 : Int) = (-192836005539 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) = N3.frac (-192836005539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P01AtanValue.lo = N3.frac (-84412474651) (549755813888) := by simp only [q11EdgeS005G023082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P01AtanValue.hi = N3.frac (-42206237325) (274877906944) := by simp only [q11EdgeS005G023082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-192836005539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1292347633315 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1292347633315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3541562703458649820819663880192000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2066931383844449037017 : Int) * (-1292347633315 : Int) * (3541562703458649820819663880192000 : Int) = (534238776427174307817810155484271 : Int) * 16105162573961251022500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) - (1 : Rat))) = N3.frac (534238776427174307817810155484271) (3541562703458649820819663880192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-84412474651 : Int) * (27668458620770701725153624064 : Int) = (-3523011075699869229206015625 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.lo) = N3.frac (-3523011075699869229206015625) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3541562703458649820819663880192000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3541562703458649820819663880192000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((534238776427174307817810155484271 : Int) * 27668458620770701725153624064 + (-3523011075699869229206015625 : Int) * 3541562703458649820819663880192000) * (3541562703458649820819663880192000 : Int) = (83293358737591046479440155484271 : Int) * 3541562703458649820819663880192000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.lo)) = N3.frac (83293358737591046479440155484271) (3541562703458649820819663880192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-192836005835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1292347633611 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1292347633611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2066931383844449037017 : Int) * (-1292347633611 : Int) * (17707813517293249104098319400960000 : Int) = (2671193882747683228707007692378387 : Int) * 16105162573961251022500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) - (1 : Rat))) = N3.frac (2671193882747683228707007692378387) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-42206237325 : Int) * (13834229310385350862576812032 : Int) = (-1761505537829066780255859375 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.hi) = N3.frac (-1761505537829066780255859375) (13834229310385350862576812032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2671193882747683228707007692378387 : Int) * 13834229310385350862576812032 + (-1761505537829066780255859375 : Int) * 17707813517293249104098319400960000) * (17707813517293249104098319400960000 : Int) = (416466794326477749979507692378387 : Int) * 17707813517293249104098319400960000 * 13834229310385350862576812032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.hi)) = N3.frac (416466794326477749979507692378387) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3541562703458649820819663880192000 : Nat) := by decide +kernel
  have hInt79 : (25859210782 : Int) * 3541562703458649820819663880192000 ≤ (83293358737591046479440155484271 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (83293358737591046479440155484271 : Int) * 1099511627776 < ((25859210782 : Int)+1) * 3541562703458649820819663880192000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.lo))) = N3.frac (25859210782) 1099511627776 := root129_rdn_cert (25859210782 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17707813517293249104098319400960000 : Nat) := by decide +kernel
  have hInt83 : ((25859210823 : Int)-1) * 17707813517293249104098319400960000 < (416466794326477749979507692378387 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (416466794326477749979507692378387 : Int) * 1099511627776 ≤ (25859210823 : Int) * 17707813517293249104098319400960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.hi))) = N3.frac (25859210823) 1099511627776 := root129_rup_cert (25859210823 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P01.g.lo = N3.frac (12929605391) (549755813888) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (25859210782 : Int) * 549755813888 = (12929605391 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.lo))) = q11EdgeS005G023082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P01.g.hi = N3.frac (25859210823) (1099511627776) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (25859210823 : Int) * 1099511627776 = (25859210823 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P01AtanValue.hi))) = q11EdgeS005G023082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P01.l.lo = N3.frac (-192836005835) (1099511627776) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-192836005835 : Int) * 1099511627776 = (-192836005835 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.lo) = q11EdgeS005G023082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P01.l.hi = N3.frac (-192836005539) (1099511627776) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-192836005539 : Int) * 1099511627776 = (-192836005539 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P01LogValue.hi) = q11EdgeS005G023082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P01.a.lo = N3.frac (-84412474651) (549755813888) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-84412474651 : Int) * 549755813888 = (-84412474651 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P01AtanValue.lo = q11EdgeS005G023082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P01.a.hi = N3.frac (-42206237325) (274877906944) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-42206237325 : Int) * 274877906944 = (-42206237325 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P01AtanValue.hi = q11EdgeS005G023082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P01_exact : edge (q11EdgeS005G023082X - pinnedEdge 1) q11EdgeS005G023082Y = q11EdgeS005G023082P01 := by
  rw [q11EdgeS005G023082P01U_exact]
  exact q11EdgeS005G023082P01AtU_exact

end Li2Lean.P0.Q11Data
end
