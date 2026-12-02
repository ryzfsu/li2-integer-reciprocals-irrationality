/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G003.Coordinates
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

def q11EdgeS005G003082P01U : Rat := ((4237454124053929767887 : Rat) / 4101382094337529002500)
def q11EdgeS005G003082P01LogArgument : Rat := ((38950537055750246815706795251840345696444769 : Rat) / 16821335083752495650232288297528645006250000)
def q11EdgeS005G003082P01AtanArgument : Rat := ((4237454124053929767887 : Rat) / 4581977695525000000000)
theorem q11EdgeS005G003082P01U_exact : q11EdgeS005G003082X - pinnedEdge 1 = q11EdgeS005G003082P01U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (12 : Int) * 8202764188675058005000) * (4101382094337529002500 : Int) = (4237454124053929767887 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 1) = N3.frac (4237454124053929767887) (4101382094337529002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P01U = N3.frac (4237454124053929767887) (4101382094337529002500) := by simp only [q11EdgeS005G003082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4237454124053929767887 : Int) * 4101382094337529002500 = (4237454124053929767887 : Int) * 4101382094337529002500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 1) = q11EdgeS005G003082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P01LogArgument_exact : q11EdgeS005G003082P01U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P01LogArgument := by
  have hBridge1 : q11EdgeS005G003082P01U = N3.frac (4237454124053929767887) (4101382094337529002500) := by simp only [q11EdgeS005G003082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4237454124053929767887 : Int) * (4237454124053929767887 : Int) * (16821335083752495650232288297528645006250000 : Int) = (17956017453461657210681170251840345696444769 : Int) * 4101382094337529002500 * 4101382094337529002500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01U * q11EdgeS005G003082P01U) = N3.frac (17956017453461657210681170251840345696444769) (16821335083752495650232288297528645006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01U ^ 2) = (q11EdgeS005G003082P01U * q11EdgeS005G003082P01U) := pow_two q11EdgeS005G003082P01U
  have hBridge8 : (q11EdgeS005G003082P01U ^ 2) = N3.frac (17956017453461657210681170251840345696444769) (16821335083752495650232288297528645006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((17956017453461657210681170251840345696444769 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 16821335083752495650232288297528645006250000) * (16821335083752495650232288297528645006250000 : Int) = (38950537055750246815706795251840345696444769 : Int) * 16821335083752495650232288297528645006250000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P01U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (38950537055750246815706795251840345696444769) (16821335083752495650232288297528645006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P01LogArgument = N3.frac (38950537055750246815706795251840345696444769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38950537055750246815706795251840345696444769 : Int) * 16821335083752495650232288297528645006250000 = (38950537055750246815706795251840345696444769 : Int) * 16821335083752495650232288297528645006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P01U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P01AtanArgument_exact : q11EdgeS005G003082P01U / q11EdgeS005G003082Y = q11EdgeS005G003082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P01U = N3.frac (4237454124053929767887) (4101382094337529002500) := by simp only [q11EdgeS005G003082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4237454124053929767887 : Int) * 1640552837735011601 * (4581977695525000000000 : Int) = (4237454124053929767887 : Int) * 4101382094337529002500 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01U / q11EdgeS005G003082Y) = N3.frac (4237454124053929767887) (4581977695525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P01AtanArgument = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237454124053929767887 : Int) * 4581977695525000000000 = (4237454124053929767887 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P01U / q11EdgeS005G003082Y) = q11EdgeS005G003082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P01LogK : Int := 1
def q11EdgeS005G003082P01LogDown : Rat := ((1272983630243 : Rat) / 1099511627776)
def q11EdgeS005G003082P01LogUp : Rat := ((318245907561 : Rat) / 274877906944)
def q11EdgeS005G003082P01LogY : Rat := ((173472002467 : Rat) / 2372495258019)
theorem q11EdgeS005G003082P01LogK_exact : logRed q11EdgeS005G003082P01LogArgument = q11EdgeS005G003082P01LogK := by
  have hBridge1 : q11EdgeS005G003082P01LogArgument = N3.frac (38950537055750246815706795251840345696444769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16821335083752495650232288297528645006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6875848809582492345414195636067737342009329 : Int) * 38950537055750246815706795251840345696444769 + (-15921328629025465820971164409176087970899381 : Int) * 16821335083752495650232288297528645006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P01LogArgument.num = (38950537055750246815706795251840345696444769 : Int) ∧ q11EdgeS005G003082P01LogArgument.den = (16821335083752495650232288297528645006250000 : Nat) := N3.canonical hInt2 (6875848809582492345414195636067737342009329) (-15921328629025465820971164409176087970899381) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 38950537055750246815706795251840345696444769 := by decide +kernel
  have hInt6 : (38950537055750246815706795251840345696444769 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 38950537055750246815706795251840345696444769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 16821335083752495650232288297528645006250000 := by decide +kernel
  have hInt9 : (16821335083752495650232288297528645006250000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 16821335083752495650232288297528645006250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (33642670167504991300464576595057290012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38950537055750246815706795251840345696444769 : Int) * 1 * (33642670167504991300464576595057290012500000 : Int) = (38950537055750246815706795251840345696444769 : Int) * 16821335083752495650232288297528645006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P01LogArgument / pow2z (1 : Int)) = N3.frac (38950537055750246815706795251840345696444769) (33642670167504991300464576595057290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33642670167504991300464576595057290012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (38950537055750246815706795251840345696444769 : Int) * 3 ≤ (4 : Int) * 33642670167504991300464576595057290012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (33642670167504991300464576595057290012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 33642670167504991300464576595057290012500000 ≤ (38950537055750246815706795251840345696444769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38950537055750246815706795251840345696444769 : Int) - (Nat.log2 16821335083752495650232288297528645006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P01LogDown_exact : rdn (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK) = q11EdgeS005G003082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogArgument = N3.frac (38950537055750246815706795251840345696444769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33642670167504991300464576595057290012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38950537055750246815706795251840345696444769 : Int) * 1 * (33642670167504991300464576595057290012500000 : Int) = (38950537055750246815706795251840345696444769 : Int) * 16821335083752495650232288297528645006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK) = N3.frac (38950537055750246815706795251840345696444769) (33642670167504991300464576595057290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33642670167504991300464576595057290012500000 : Nat) := by decide +kernel
  have hInt17 : (1272983630243 : Int) * 33642670167504991300464576595057290012500000 ≤ (38950537055750246815706795251840345696444769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (38950537055750246815706795251840345696444769 : Int) * 1099511627776 < ((1272983630243 : Int)+1) * 33642670167504991300464576595057290012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK)) = N3.frac (1272983630243) 1099511627776 := root129_rdn_cert (1272983630243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P01LogDown = N3.frac (1272983630243) (1099511627776) := by simp only [q11EdgeS005G003082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1272983630243 : Int) * 1099511627776 = (1272983630243 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK)) = q11EdgeS005G003082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P01LogUp_exact : rup (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK) = q11EdgeS005G003082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogArgument = N3.frac (38950537055750246815706795251840345696444769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16821335083752495650232288297528645006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33642670167504991300464576595057290012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38950537055750246815706795251840345696444769 : Int) * 1 * (33642670167504991300464576595057290012500000 : Int) = (38950537055750246815706795251840345696444769 : Int) * 16821335083752495650232288297528645006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK) = N3.frac (38950537055750246815706795251840345696444769) (33642670167504991300464576595057290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33642670167504991300464576595057290012500000 : Nat) := by decide +kernel
  have hInt17 : ((1272983630244 : Int)-1) * 33642670167504991300464576595057290012500000 < (38950537055750246815706795251840345696444769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (38950537055750246815706795251840345696444769 : Int) * 1099511627776 ≤ (1272983630244 : Int) * 33642670167504991300464576595057290012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK)) = N3.frac (1272983630244) 1099511627776 := root129_rup_cert (1272983630244 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P01LogUp = N3.frac (318245907561) (274877906944) := by simp only [q11EdgeS005G003082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1272983630244 : Int) * 274877906944 = (318245907561 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P01LogArgument / pow2z q11EdgeS005G003082P01LogK)) = q11EdgeS005G003082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P01LogY_exact : logCoordinate q11EdgeS005G003082P01LogDown = q11EdgeS005G003082P01LogY := by
  have hBridge1 : q11EdgeS005G003082P01LogDown = N3.frac (1272983630243) (1099511627776) := by simp only [q11EdgeS005G003082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1272983630243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (173472002467 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P01LogDown - (1 : Rat)) = N3.frac (173472002467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1272983630243 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2372495258019 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P01LogDown + (1 : Rat)) = N3.frac (2372495258019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173472002467 : Int) * 1099511627776 * (2372495258019 : Int) = (173472002467 : Int) * 1099511627776 * (2372495258019 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P01LogDown - (1 : Rat)) / (q11EdgeS005G003082P01LogDown + (1 : Rat))) = N3.frac (173472002467) (2372495258019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P01LogDown = ((q11EdgeS005G003082P01LogDown - (1 : Rat)) / (q11EdgeS005G003082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P01LogDown = N3.frac (173472002467) (2372495258019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173472002467 : Int) * 2372495258019 = (173472002467 : Int) * 2372495258019 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P01LogDown = q11EdgeS005G003082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P01LogH0 : Rat := ((80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996 : Rat) / 80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755)
def q11EdgeS005G003082P01LogH1 : Rat := ((4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969 : Rat) / 14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955)
def q11EdgeS005G003082P01LogH2 : Rat := ((510530012796637115353441902890885749495938905241621774128590800842690625056 : Rat) / 2542898840190461449216768525638533922869150157225654772143305832169786840155)
def q11EdgeS005G003082P01LogH3 : Rat := ((12961651233924419812124658362190620371734513316645 : Rat) / 90354205881437275249812610956446361685384934874471)
def q11EdgeS005G003082P01LogH4 : Rat := ((767739556337138924797812 : Rat) / 6879563471394339469094219)
def q11EdgeS005G003082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P01LogP1 : Rat := ((30092535639910854086089 : Rat) / 5628733749322641383804361)
def q11EdgeS005G003082P01LogP2 : Rat := ((905560701239304956416953668417887027423315921 : Rat) / 31682643620763719892791435010701970980589522618321)
def q11EdgeS005G003082P01LogP3 : Rat := ((27250617676146449533491961096439786427484135123152721822752378322969 : Rat) / 178333165415954439295721429070754327058355985052188776228231837580738297881)
def q11EdgeS005G003082P01LogP4 : Rat := ((820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241 : Rat) / 1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041)
def q11EdgeS005G003082P01LogP5 : Rat := ((24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449 : Rat) / 5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801)
def q11EdgeS005G003082P01LogP6 : Rat := ((742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961 : Rat) / 31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161)
theorem q11EdgeS005G003082P01LogH6_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 6 0 = q11EdgeS005G003082P01LogH6 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P01LogH5_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 5 1 = q11EdgeS005G003082P01LogH5 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30092535639910854086089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5628733749322641383804361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH6)) = q11EdgeS005G003082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 5 0 q11EdgeS005G003082P01LogH6 q11EdgeS005G003082P01LogH5 q11EdgeS005G003082P01LogH6_exact hBridge32
theorem q11EdgeS005G003082P01LogH4_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 4 2 = q11EdgeS005G003082P01LogH4 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH4 = N3.frac (767739556337138924797812) (6879563471394339469094219) := by simp only [q11EdgeS005G003082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61916071242549055221847971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30092535639910854086089 : Int) * (1 : Int) * (61916071242549055221847971 : Int) = (30092535639910854086089 : Int) * 5628733749322641383804361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH5) = N3.frac (30092535639910854086089) (61916071242549055221847971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61916071242549055221847971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6879563471394339469094219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61916071242549055221847971 + (30092535639910854086089 : Int) * 9) * (6879563471394339469094219 : Int) = (767739556337138924797812 : Int) * 9 * 61916071242549055221847971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH5)) = N3.frac (767739556337138924797812) (6879563471394339469094219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6879563471394339469094219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6879563471394339469094219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (767739556337138924797812 : Int) * 6879563471394339469094219 = (767739556337138924797812 : Int) * 6879563471394339469094219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH5)) = q11EdgeS005G003082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 4 1 q11EdgeS005G003082P01LogH5 q11EdgeS005G003082P01LogH4 q11EdgeS005G003082P01LogH5_exact hBridge32
theorem q11EdgeS005G003082P01LogH3_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 3 3 = q11EdgeS005G003082P01LogH3 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH3 = N3.frac (12961651233924419812124658362190620371734513316645) (90354205881437275249812610956446361685384934874471) := by simp only [q11EdgeS005G003082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P01LogH4 = N3.frac (767739556337138924797812) (6879563471394339469094219) := by simp only [q11EdgeS005G003082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6879563471394339469094219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12907743697348182178544658708063765955054990696353 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30092535639910854086089 : Int) * (767739556337138924797812 : Int) * (12907743697348182178544658708063765955054990696353 : Int) = (7701076653748233368571379160979202382788945756 : Int) * 5628733749322641383804361 * 6879563471394339469094219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH4) = N3.frac (7701076653748233368571379160979202382788945756) (12907743697348182178544658708063765955054990696353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12907743697348182178544658708063765955054990696353 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90354205881437275249812610956446361685384934874471 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12907743697348182178544658708063765955054990696353 + (7701076653748233368571379160979202382788945756 : Int) * 7) * (90354205881437275249812610956446361685384934874471 : Int) = (12961651233924419812124658362190620371734513316645 : Int) * 7 * 12907743697348182178544658708063765955054990696353 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH4)) = N3.frac (12961651233924419812124658362190620371734513316645) (90354205881437275249812610956446361685384934874471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90354205881437275249812610956446361685384934874471 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90354205881437275249812610956446361685384934874471 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12961651233924419812124658362190620371734513316645 : Int) * 90354205881437275249812610956446361685384934874471 = (12961651233924419812124658362190620371734513316645 : Int) * 90354205881437275249812610956446361685384934874471 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH4)) = q11EdgeS005G003082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 3 2 q11EdgeS005G003082P01LogH4 q11EdgeS005G003082P01LogH3 q11EdgeS005G003082P01LogH4_exact hBridge32
theorem q11EdgeS005G003082P01LogH2_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 2 4 = q11EdgeS005G003082P01LogH2 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH2 = N3.frac (510530012796637115353441902890885749495938905241621774128590800842690625056) (2542898840190461449216768525638533922869150157225654772143305832169786840155) := by simp only [q11EdgeS005G003082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P01LogH3 = N3.frac (12961651233924419812124658362190620371734513316645) (90354205881437275249812610956446361685384934874471) := by simp only [q11EdgeS005G003082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90354205881437275249812610956446361685384934874471 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (508579768038092289843353705127706784573830031445130954428661166433957368031 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30092535639910854086089 : Int) * (12961651233924419812124658362190620371734513316645 : Int) * (508579768038092289843353705127706784573830031445130954428661166433957368031 : Int) = (390048951708965102017639552635792984421774759298163939985926881746651405 : Int) * 5628733749322641383804361 * 90354205881437275249812610956446361685384934874471 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH3) = N3.frac (390048951708965102017639552635792984421774759298163939985926881746651405) (508579768038092289843353705127706784573830031445130954428661166433957368031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (508579768038092289843353705127706784573830031445130954428661166433957368031 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2542898840190461449216768525638533922869150157225654772143305832169786840155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 508579768038092289843353705127706784573830031445130954428661166433957368031 + (390048951708965102017639552635792984421774759298163939985926881746651405 : Int) * 5) * (2542898840190461449216768525638533922869150157225654772143305832169786840155 : Int) = (510530012796637115353441902890885749495938905241621774128590800842690625056 : Int) * 5 * 508579768038092289843353705127706784573830031445130954428661166433957368031 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH3)) = N3.frac (510530012796637115353441902890885749495938905241621774128590800842690625056) (2542898840190461449216768525638533922869150157225654772143305832169786840155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2542898840190461449216768525638533922869150157225654772143305832169786840155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2542898840190461449216768525638533922869150157225654772143305832169786840155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (510530012796637115353441902890885749495938905241621774128590800842690625056 : Int) * 2542898840190461449216768525638533922869150157225654772143305832169786840155 = (510530012796637115353441902890885749495938905241621774128590800842690625056 : Int) * 2542898840190461449216768525638533922869150157225654772143305832169786840155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH3)) = q11EdgeS005G003082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 2 3 q11EdgeS005G003082P01LogH3 q11EdgeS005G003082P01LogH2 q11EdgeS005G003082P01LogH3_exact hBridge32
theorem q11EdgeS005G003082P01LogH1_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 1 5 = q11EdgeS005G003082P01LogH1 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH1 = N3.frac (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969) (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955) := by simp only [q11EdgeS005G003082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P01LogH2 = N3.frac (510530012796637115353441902890885749495938905241621774128590800842690625056) (2542898840190461449216768525638533922869150157225654772143305832169786840155) := by simp only [q11EdgeS005G003082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2542898840190461449216768525638533922869150157225654772143305832169786840155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30092535639910854086089 : Int) * (510530012796637115353441902890885749495938905241621774128590800842690625056 : Int) * (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) = (15363142605326946801350490918777793139662002618194984368073863416004319225415887951125151044445984 : Int) * 5628733749322641383804361 * 2542898840190461449216768525638533922869150157225654772143305832169786840155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH2) = N3.frac (15363142605326946801350490918777793139662002618194984368073863416004319225415887951125151044445984) (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 + (15363142605326946801350490918777793139662002618194984368073863416004319225415887951125151044445984 : Int) * 3) * (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) = (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969 : Int) * 3 * 14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH2)) = N3.frac (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969) (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969 : Int) * 14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 = (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969 : Int) * 14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH2)) = q11EdgeS005G003082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 1 4 q11EdgeS005G003082P01LogH2 q11EdgeS005G003082P01LogH1 q11EdgeS005G003082P01LogH2_exact hBridge32
theorem q11EdgeS005G003082P01LogH0_exact : hsum (q11EdgeS005G003082P01LogY ^ 2) 0 6 = q11EdgeS005G003082P01LogH0 := by
  have hBridge1 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge8 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P01LogH0 = N3.frac (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996) (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755) := by simp only [q11EdgeS005G003082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P01LogH1 = N3.frac (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969) (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955) := by simp only [q11EdgeS005G003082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30092535639910854086089 : Int) * (4786463316903144396055827069705614423870090366599112965728352460197224336350650698113702166677417969 : Int) * (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) = (144036817953033793519589444303336971510502880987360789574297910012674871168878696855407994008042544471868795884827761533241 : Int) * 5628733749322641383804361 * 14313300522893452347763429736360509892191285091942753944080835790343660051375704430487731046898915955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH1) = N3.frac (144036817953033793519589444303336971510502880987360789574297910012674871168878696855407994008042544471868795884827761533241) (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 + (144036817953033793519589444303336971510502880987360789574297910012674871168878696855407994008042544471868795884827761533241 : Int) * 1) * (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) = (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996 : Int) * 1 * 80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH1)) = N3.frac (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996) (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996 : Int) * 80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 = (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996 : Int) * 80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P01LogY ^ 2) * q11EdgeS005G003082P01LogH1)) = q11EdgeS005G003082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 0 5 q11EdgeS005G003082P01LogH1 q11EdgeS005G003082P01LogH0 q11EdgeS005G003082P01LogH1_exact hBridge32
theorem q11EdgeS005G003082P01LogP0_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P01LogP0 := by
  have hBridge1 : q11EdgeS005G003082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P01LogP1_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P01LogP1 := by
  have hBridge1 : q11EdgeS005G003082P01LogP1 = N3.frac (30092535639910854086089) (5628733749322641383804361) := by simp only [q11EdgeS005G003082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge10 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30092535639910854086089 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 1 * 5628733749322641383804361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogP0 * (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30092535639910854086089 : Int) * 5628733749322641383804361 = (30092535639910854086089 : Int) * 5628733749322641383804361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P01LogP0 * (q11EdgeS005G003082P01LogY ^ 2)) = q11EdgeS005G003082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 0 q11EdgeS005G003082P01LogP0 q11EdgeS005G003082P01LogP1 q11EdgeS005G003082P01LogP0_exact hBridge19
theorem q11EdgeS005G003082P01LogP2_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P01LogP2 := by
  have hBridge1 : q11EdgeS005G003082P01LogP2 = N3.frac (905560701239304956416953668417887027423315921) (31682643620763719892791435010701970980589522618321) := by simp only [q11EdgeS005G003082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P01LogP1 = N3.frac (30092535639910854086089) (5628733749322641383804361) := by simp only [q11EdgeS005G003082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge10 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge9.trans hBridge8
  have hInt11 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31682643620763719892791435010701970980589522618321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30092535639910854086089 : Int) * (30092535639910854086089 : Int) * (31682643620763719892791435010701970980589522618321 : Int) = (905560701239304956416953668417887027423315921 : Int) * 5628733749322641383804361 * 5628733749322641383804361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogP1 * (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (905560701239304956416953668417887027423315921) (31682643620763719892791435010701970980589522618321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31682643620763719892791435010701970980589522618321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31682643620763719892791435010701970980589522618321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (905560701239304956416953668417887027423315921 : Int) * 31682643620763719892791435010701970980589522618321 = (905560701239304956416953668417887027423315921 : Int) * 31682643620763719892791435010701970980589522618321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P01LogP1 * (q11EdgeS005G003082P01LogY ^ 2)) = q11EdgeS005G003082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 1 q11EdgeS005G003082P01LogP1 q11EdgeS005G003082P01LogP2 q11EdgeS005G003082P01LogP1_exact hBridge19
theorem q11EdgeS005G003082P01LogP3_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P01LogP3 := by
  have hBridge1 : q11EdgeS005G003082P01LogP3 = N3.frac (27250617676146449533491961096439786427484135123152721822752378322969) (178333165415954439295721429070754327058355985052188776228231837580738297881) := by simp only [q11EdgeS005G003082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P01LogP2 = N3.frac (905560701239304956416953668417887027423315921) (31682643620763719892791435010701970980589522618321) := by simp only [q11EdgeS005G003082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge10 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge9.trans hBridge8
  have hInt11 : (31682643620763719892791435010701970980589522618321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178333165415954439295721429070754327058355985052188776228231837580738297881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (905560701239304956416953668417887027423315921 : Int) * (30092535639910854086089 : Int) * (178333165415954439295721429070754327058355985052188776228231837580738297881 : Int) = (27250617676146449533491961096439786427484135123152721822752378322969 : Int) * 31682643620763719892791435010701970980589522618321 * 5628733749322641383804361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogP2 * (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (27250617676146449533491961096439786427484135123152721822752378322969) (178333165415954439295721429070754327058355985052188776228231837580738297881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178333165415954439295721429070754327058355985052188776228231837580738297881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (178333165415954439295721429070754327058355985052188776228231837580738297881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27250617676146449533491961096439786427484135123152721822752378322969 : Int) * 178333165415954439295721429070754327058355985052188776228231837580738297881 = (27250617676146449533491961096439786427484135123152721822752378322969 : Int) * 178333165415954439295721429070754327058355985052188776228231837580738297881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P01LogP2 * (q11EdgeS005G003082P01LogY ^ 2)) = q11EdgeS005G003082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 2 q11EdgeS005G003082P01LogP2 q11EdgeS005G003082P01LogP3 q11EdgeS005G003082P01LogP2_exact hBridge19
theorem q11EdgeS005G003082P01LogP4_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P01LogP4 := by
  have hBridge1 : q11EdgeS005G003082P01LogP4 = N3.frac (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241) (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041) := by simp only [q11EdgeS005G003082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P01LogP3 = N3.frac (27250617676146449533491961096439786427484135123152721822752378322969) (178333165415954439295721429070754327058355985052188776228231837580738297881) := by simp only [q11EdgeS005G003082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge10 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge9.trans hBridge8
  have hInt11 : (178333165415954439295721429070754327058355985052188776228231837580738297881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27250617676146449533491961096439786427484135123152721822752378322969 : Int) * (30092535639910854086089 : Int) * (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 : Int) = (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241 : Int) * 178333165415954439295721429070754327058355985052188776228231837580738297881 * 5628733749322641383804361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogP3 * (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241) (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241 : Int) * 1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 = (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241 : Int) * 1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P01LogP3 * (q11EdgeS005G003082P01LogY ^ 2)) = q11EdgeS005G003082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 3 q11EdgeS005G003082P01LogP3 q11EdgeS005G003082P01LogP4 q11EdgeS005G003082P01LogP3_exact hBridge19
theorem q11EdgeS005G003082P01LogP5_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P01LogP5 := by
  have hBridge1 : q11EdgeS005G003082P01LogP5 = N3.frac (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449) (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801) := by simp only [q11EdgeS005G003082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P01LogP4 = N3.frac (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241) (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041) := by simp only [q11EdgeS005G003082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge10 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge9.trans hBridge8
  have hInt11 : (1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (820040183629021729228688886679766769707940829358589343660174843656191648596110102972078241 : Int) * (30092535639910854086089 : Int) * (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 : Int) = (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449 : Int) * 1003789906800320034778214552939568226205622590863517809065409263218906029576997453566672047444859041 * 5628733749322641383804361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogP4 * (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449) (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449 : Int) * 5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 = (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449 : Int) * 5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P01LogP4 * (q11EdgeS005G003082P01LogY ^ 2)) = q11EdgeS005G003082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 4 q11EdgeS005G003082P01LogP4 q11EdgeS005G003082P01LogP5 q11EdgeS005G003082P01LogP4_exact hBridge19
theorem q11EdgeS005G003082P01LogP6_exact : (q11EdgeS005G003082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P01LogP6 := by
  have hBridge1 : q11EdgeS005G003082P01LogP6 = N3.frac (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961) (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161) := by simp only [q11EdgeS005G003082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P01LogP5 = N3.frac (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449) (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801) := by simp only [q11EdgeS005G003082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge10 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge9.trans hBridge8
  have hInt11 : (5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24677088452015377693535396630247833732400524875406565508430936784377043151797016493863468396911983007891057689449 : Int) * (30092535639910854086089 : Int) * (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 : Int) = (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961 : Int) * 5650066125636390148335895798181158297457042534693164697840236611349044374103258294479571211330619901467867540983087966077801 * 5628733749322641383804361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P01LogP5 * (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961) (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961 : Int) * 31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 = (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961 : Int) * 31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P01LogP5 * (q11EdgeS005G003082P01LogY ^ 2)) = q11EdgeS005G003082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01LogY ^ 2) 5 q11EdgeS005G003082P01LogP5 q11EdgeS005G003082P01LogP6 q11EdgeS005G003082P01LogP5_exact hBridge19
def q11EdgeS005G003082P01LogPositive : QI := ⟨((230799732189 : Rat) / 274877906944), ((461599464379 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P01LogPositive_exact : logPos q11EdgeS005G003082P01LogArgument q11EdgeS005G003082P01LogK = q11EdgeS005G003082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P01LogArgument q11EdgeS005G003082P01LogK q11EdgeS005G003082P01LogDown q11EdgeS005G003082P01LogUp q11EdgeS005G003082P01LogY q11EdgeS005G003082P01LogH0 q11EdgeS005G003082P01LogP6 q11EdgeS005G003082P01LogPositive
    q11EdgeS005G003082P01LogDown_exact q11EdgeS005G003082P01LogUp_exact q11EdgeS005G003082P01LogY_exact q11EdgeS005G003082P01LogH0_exact q11EdgeS005G003082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P01LogDown = N3.frac (1272983630243) (1099511627776) := by simp only [q11EdgeS005G003082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P01LogUp = N3.frac (318245907561) (274877906944) := by simp only [q11EdgeS005G003082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P01LogY = N3.frac (173472002467) (2372495258019) := by simp only [q11EdgeS005G003082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P01LogH0 = N3.frac (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996) (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755) := by simp only [q11EdgeS005G003082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P01LogP6 = N3.frac (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961) (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161) := by simp only [q11EdgeS005G003082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1272983630243 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2372495258019 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2372495258019 ≤ (173472002467 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173472002467 : Int) * (80709794535360819242012918418368001583397961246056561110629523664434233538937561784804849340759474472809980028421452463012996 : Int) * (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) = (14000889676749175154285606053917003708789071039518694163004660989039770240625830858492631747953790879400916379912546931779513668365061132 : Int) * 2372495258019 * 80565757717407785448493328974064664611887458365069200321055225754421558667768683087949441346751431928338111232536624701479755 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0) = N3.frac (14000889676749175154285606053917003708789071039518694163004660989039770240625830858492631747953790879400916379912546931779513668365061132) (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (14000889676749175154285606053917003708789071039518694163004660989039770240625830858492631747953790879400916379912546931779513668365061132 : Int) * (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) = (28001779353498350308571212107834007417578142079037388326009321978079540481251661716985263495907581758801832759825093863559027336730122264 : Int) * 1 * 191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) = N3.frac (28001779353498350308571212107834007417578142079037388326009321978079540481251661716985263495907581758801832759825093863559027336730122264) (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (75451797379673994913639932419134368736388340025839811863857385226082010818337492035220454164574972944383518021724284524665501853811057027337671811977207649251059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173472002467 : Int) * (742596163731505321468057425582952782415825704683375813050538477972514400008000489828679435090778914794537069941574333399909644872974961 : Int) * (75451797379673994913639932419134368736388340025839811863857385226082010818337492035220454164574972944383518021724284524665501853811057027337671811977207649251059 : Int) = (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * 2372495258019 * 31802717887274168483830842378839259509782503470510179750132799553452042190265951306531716191000652502359819521367173140946073732524645419721089090161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) = N3.frac (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787) (75451797379673994913639932419134368736388340025839811863857385226082010818337492035220454164574972944383518021724284524665501853811057027337671811977207649251059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2372495258019 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (173472002467 : Int) * (173472002467 : Int) * (5628733749322641383804361 : Int) = (30092535639910854086089 : Int) * 2372495258019 * 2372495258019 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) = N3.frac (30092535639910854086089) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082P01LogY ^ 2) = (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogY) := pow_two q11EdgeS005G003082P01LogY
  have hBridge38 : (q11EdgeS005G003082P01LogY ^ 2) = N3.frac (30092535639910854086089) (5628733749322641383804361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5628733749322641383804361 - (30092535639910854086089 : Int) * 1) * (5628733749322641383804361 : Int) = (5598641213682730529718272 : Int) * 1 * 5628733749322641383804361 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2)) = N3.frac (5598641213682730529718272) (5628733749322641383804361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75451797379673994913639932419134368736388340025839811863857385226082010818337492035220454164574972944383518021724284524665501853811057027337671811977207649251059 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5628733749322641383804361 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (75048414309366857525522002610898651521478454767736127428972419314035849485916116430322050818894770145521257800139720978252518269044551744315225015817336749293568 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5598641213682730529718272 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * 5628733749322641383804361 * (75048414309366857525522002610898651521478454767736127428972419314035849485916116430322050818894770145521257800139720978252518269044551744315225015817336749293568 : Int) = (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * 75451797379673994913639932419134368736388340025839811863857385226082010818337492035220454164574972944383518021724284524665501853811057027337671811977207649251059 * (5598641213682730529718272 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))) = N3.frac (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787) (75048414309366857525522002610898651521478454767736127428972419314035849485916116430322050818894770145521257800139720978252518269044551744315225015817336749293568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (75048414309366857525522002610898651521478454767736127428972419314035849485916116430322050818894770145521257800139720978252518269044551744315225015817336749293568 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * (37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 : Int) = (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * 1 * 75048414309366857525522002610898651521478454767736127428972419314035849485916116430322050818894770145521257800139720978252518269044551744315225015817336749293568 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2)))) = N3.frac (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787) (37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G003082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G003082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((318245907561 : Int) * 1099511627776 - (1272983630243 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082P01LogUp - q11EdgeS005G003082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1272983630243 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1272983630243 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1272983630243 : Int) = (1 : Int) * 1099511627776 * (1272983630243 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082P01LogUp - q11EdgeS005G003082P01LogDown) / q11EdgeS005G003082P01LogDown) = N3.frac (1) (1272983630243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((28001779353498350308571212107834007417578142079037388326009321978079540481251661716985263495907581758801832759825093863559027336730122264 : Int) * 37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 - (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * 191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345) * (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) = (2116420865256721801555207581930440641308254700916138218680519695807540056321157757052126936074646921065689509091608492306485855011637784804897173157593971296822413 : Int) * 191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 * 37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) = N3.frac (2116420865256721801555207581930440641308254700916138218680519695807540056321157757052126936074646921065689509091608492306485855011637784804897173157593971296822413) (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2116420865256721801555207581930440641308254700916138218680519695807540056321157757052126936074646921065689509091608492306485855011637784804897173157593971296822413 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840) * (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 : Int) = (1156825375192922410809609705700597250267429878308877904374019216258949877511672255897042337179562865373019539399633536407108938809944436213553815743695674566079040035300735360253 : Int) * 14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogK : Rat) * L2.lo)) = N3.frac (1156825375192922410809609705700597250267429878308877904374019216258949877511672255897042337179562865373019539399633536407108938809944436213553815743695674566079040035300735360253) (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((28001779353498350308571212107834007417578142079037388326009321978079540481251661716985263495907581758801832759825093863559027336730122264 : Int) * 37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 + (128819643546816427051330485792423653984382630862676582495391141646526443156380885791297887371419766276189517395027734309413006412981806336221228787 : Int) * 191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345) * (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) = (2116420865256820992680738630579270165782314867129706193306283956776061507500225582413357349356706220438965502311641158234880026367056032819835169148472861642988403 : Int) * 191141878143257624425462574159123795027570634028424972312491915464584669761584007681752451517587945340280241926508101529004580189829905345 * 37524207154683428762761001305449325760739227383868063714486209657017924742958058215161025409447385072760628900069860489126259134522275872157612507908668374646784 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) = N3.frac (2116420865256820992680738630579270165782314867129706193306283956776061507500225582413357349356706220438965502311641158234880026367056032819835169148472861642988403) (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1272983630243 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2116420865256820992680738630579270165782314867129706193306283956776061507500225582413357349356706220438965502311641158234880026367056032819835169148472861642988403 : Int) * 1272983630243 + (1 : Int) * 14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840) * (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) = (2116420865268169779429705202045443779213869994318589766487732092324344476213436088999941419815096220050546111048454807757993830630349627043675056873020889097575283 : Int) * 14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 * 1272983630243 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogUp - q11EdgeS005G003082P01LogDown) / q11EdgeS005G003082P01LogDown)) = N3.frac (2116420865268169779429705202045443779213869994318589766487732092324344476213436088999941419815096220050546111048454807757993830630349627043675056873020889097575283) (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2116420865268169779429705202045443779213869994318589766487732092324344476213436088999941419815096220050546111048454807757993830630349627043675056873020889097575283 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840) * (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 : Int) = (1156825375194014175058357001067795837492321376770129119185830377210525502399363326707910255648656965504788109034975520078728432079410716056606822247966036848978281560525882352387 : Int) * 14446819754553120073662985502597990417884602542789204530077190717951901026038852412836994782637243253012842126526896288313609766791076210780680815544837324239011840 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogUp - q11EdgeS005G003082P01LogDown) / q11EdgeS005G003082P01LogDown)) + ((q11EdgeS005G003082P01LogK : Rat) * L2.hi)) = N3.frac (1156825375194014175058357001067795837492321376770129119185830377210525502399363326707910255648656965504788109034975520078728432079410716056606822247966036848978281560525882352387) (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (923198928756 : Int) * 1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 ≤ (1156825375192922410809609705700597250267429878308877904374019216258949877511672255897042337179562865373019539399633536407108938809944436213553815743695674566079040035300735360253 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1156825375192922410809609705700597250267429878308877904374019216258949877511672255897042337179562865373019539399633536407108938809944436213553815743695674566079040035300735360253 : Int) * 1099511627776 < ((923198928756 : Int)+1) * 1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogK : Rat) * L2.lo))) = N3.frac (923198928756) 1099511627776 := root129_rdn_cert (923198928756 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((923198928758 : Int)-1) * 1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 < (1156825375194014175058357001067795837492321376770129119185830377210525502399363326707910255648656965504788109034975520078728432079410716056606822247966036848978281560525882352387 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1156825375194014175058357001067795837492321376770129119185830377210525502399363326707910255648656965504788109034975520078728432079410716056606822247966036848978281560525882352387 : Int) * 1099511627776 ≤ (923198928758 : Int) * 1377756095366775519720362234363364259518108610419197514541358062548818686107526055606555441154217076588901722576799038726197220496280308797901231340869648384000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogUp - q11EdgeS005G003082P01LogDown) / q11EdgeS005G003082P01LogDown)) + ((q11EdgeS005G003082P01LogK : Rat) * L2.hi))) = N3.frac (923198928758) 1099511627776 := root129_rup_cert (923198928758 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082P01LogPositive.lo = N3.frac (230799732189) (274877906944) := by simp only [q11EdgeS005G003082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082P01LogPositive.hi = N3.frac (461599464379) (549755813888) := by simp only [q11EdgeS005G003082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (923198928756 : Int) * 274877906944 = (230799732189 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogK : Rat) * L2.lo))) = q11EdgeS005G003082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (923198928758 : Int) * 549755813888 = (461599464379 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P01LogY * q11EdgeS005G003082P01LogP6) / ((1 : Rat) - (q11EdgeS005G003082P01LogY ^ 2))))) + ((q11EdgeS005G003082P01LogUp - q11EdgeS005G003082P01LogDown) / q11EdgeS005G003082P01LogDown)) + ((q11EdgeS005G003082P01LogK : Rat) * L2.hi))) = q11EdgeS005G003082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082P01LogValue : QI := ⟨((230799732189 : Rat) / 274877906944), ((461599464379 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P01LogValue_exact : logI q11EdgeS005G003082P01LogArgument = q11EdgeS005G003082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P01LogArgument q11EdgeS005G003082P01LogK q11EdgeS005G003082P01LogPositive q11EdgeS005G003082P01LogValue q11EdgeS005G003082P01LogK_exact q11EdgeS005G003082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P01LogArgument = N3.frac (38950537055750246815706795251840345696444769) (16821335083752495650232288297528645006250000) := by simp only [q11EdgeS005G003082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16821335083752495650232288297528645006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16821335083752495650232288297528645006250000 < (38950537055750246815706795251840345696444769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P01LogPositive.lo = N3.frac (230799732189) (274877906944) := by simp only [q11EdgeS005G003082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P01LogPositive.hi = N3.frac (461599464379) (549755813888) := by simp only [q11EdgeS005G003082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P01LogValue.lo = N3.frac (230799732189) (274877906944) := by simp only [q11EdgeS005G003082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P01LogValue.hi = N3.frac (461599464379) (549755813888) := by simp only [q11EdgeS005G003082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (230799732189 : Int) * 274877906944 = (230799732189 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P01LogPositive.lo = q11EdgeS005G003082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (461599464379 : Int) * 549755813888 = (461599464379 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P01LogPositive.hi = q11EdgeS005G003082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P01AtanMagnitude : Rat := ((4237454124053929767887 : Rat) / 4581977695525000000000)
def q11EdgeS005G003082P01AtanReduced : Rat := ((4237454124053929767887 : Rat) / 4581977695525000000000)
def q11EdgeS005G003082P01AtanRatio : Rat := ((3203883409640719071548 : Rat) / 31040273154261789303661)
def q11EdgeS005G003082P01AtanDown : Rat := ((113488275229 : Rat) / 1099511627776)
def q11EdgeS005G003082P01AtanUp : Rat := ((56744137615 : Rat) / 549755813888)
def q11EdgeS005G003082P01AtanIndex : Nat := 3
theorem q11EdgeS005G003082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P01AtanArgument = q11EdgeS005G003082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P01AtanArgument = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4581977695525000000000 ≤ (4237454124053929767887 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P01AtanMagnitude = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4237454124053929767887 : Int) * 4581977695525000000000 = (4237454124053929767887 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P01AtanArgument = q11EdgeS005G003082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P01AtanMagnitude = q11EdgeS005G003082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P01AtanMagnitude = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4237454124053929767887 : Int) * 1 ≤ (1 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P01AtanReduced = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4237454124053929767887 : Int) * 4581977695525000000000 = (4237454124053929767887 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P01AtanMagnitude = q11EdgeS005G003082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P01AtanIndex_exact : atIdx q11EdgeS005G003082P01AtanReduced = q11EdgeS005G003082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P01AtanReduced = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4581977695525000000000 ≤ (4237454124053929767887 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4581977695525000000000 ≤ (4237454124053929767887 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4581977695525000000000 ≤ (4237454124053929767887 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G003082P01AtanIndex]
theorem q11EdgeS005G003082P01AtanRatio_exact : (q11EdgeS005G003082P01AtanReduced - (q11EdgeS005G003082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P01AtanReduced * ((q11EdgeS005G003082P01AtanIndex : Rat) / 4)) = q11EdgeS005G003082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P01AtanReduced = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G003082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4237454124053929767887 : Int) * 4 - (3 : Int) * 4581977695525000000000) * (4581977695525000000000 : Int) = (800970852410179767887 : Int) * 4581977695525000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P01AtanReduced - ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (800970852410179767887) (4581977695525000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4237454124053929767887 : Int) * (3 : Int) * (18327910782100000000000 : Int) = (12712362372161789303661 : Int) * 4581977695525000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P01AtanReduced * ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12712362372161789303661) (18327910782100000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18327910782100000000000 + (12712362372161789303661 : Int) * 1) * (18327910782100000000000 : Int) = (31040273154261789303661 : Int) * 1 * 18327910782100000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P01AtanReduced * ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (31040273154261789303661) (18327910782100000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31040273154261789303661 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31040273154261789303661 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (800970852410179767887 : Int) * 18327910782100000000000 * (31040273154261789303661 : Int) = (3203883409640719071548 : Int) * 4581977695525000000000 * (31040273154261789303661 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P01AtanReduced - ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P01AtanReduced * ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3203883409640719071548) (31040273154261789303661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P01AtanRatio = N3.frac (3203883409640719071548) (31040273154261789303661) := by simp only [q11EdgeS005G003082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (31040273154261789303661 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (31040273154261789303661 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3203883409640719071548 : Int) * 31040273154261789303661 = (3203883409640719071548 : Int) * 31040273154261789303661 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P01AtanReduced - ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P01AtanReduced * ((q11EdgeS005G003082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P01AtanDown_exact : rdn q11EdgeS005G003082P01AtanRatio = q11EdgeS005G003082P01AtanDown := by
  have hBridge1 : q11EdgeS005G003082P01AtanRatio = N3.frac (3203883409640719071548) (31040273154261789303661) := by simp only [q11EdgeS005G003082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (31040273154261789303661 : Nat) := by decide +kernel
  have hInt3 : (113488275229 : Int) * 31040273154261789303661 ≤ (3203883409640719071548 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3203883409640719071548 : Int) * 1099511627776 < ((113488275229 : Int)+1) * 31040273154261789303661 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P01AtanRatio) = N3.frac (113488275229) 1099511627776 := root129_rdn_cert (113488275229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (113488275229 : Int) * 1099511627776 = (113488275229 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P01AtanRatio) = q11EdgeS005G003082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P01AtanUp_exact : rup q11EdgeS005G003082P01AtanRatio = q11EdgeS005G003082P01AtanUp := by
  have hBridge1 : q11EdgeS005G003082P01AtanRatio = N3.frac (3203883409640719071548) (31040273154261789303661) := by simp only [q11EdgeS005G003082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (31040273154261789303661 : Nat) := by decide +kernel
  have hInt3 : ((113488275230 : Int)-1) * 31040273154261789303661 < (3203883409640719071548 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3203883409640719071548 : Int) * 1099511627776 ≤ (113488275230 : Int) * 31040273154261789303661 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P01AtanRatio) = N3.frac (113488275230) 1099511627776 := root129_rup_cert (113488275230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P01AtanUp = N3.frac (56744137615) (549755813888) := by simp only [q11EdgeS005G003082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (113488275230 : Int) * 549755813888 = (56744137615 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P01AtanRatio) = q11EdgeS005G003082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P01AtanH0 : Rat := ((1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G003082P01AtanH1 : Rat := ((350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G003082P01AtanH2 : Rat := ((173597699861580430177940035007440383546785040879504149234496372528555311899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G003082P01AtanH3 : Rat := ((143500186799244584444380843828454555186153018416495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G003082P01AtanH4 : Rat := ((13182267718230841626745967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P01AtanP1 : Rat := ((12879588614453255002441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082P01AtanP2 : Rat := ((165883802877553916933560731710785790915958481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082P01AtanP3 : Rat := ((2136515138863951528186778658063575594360557442551976210931509652121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082P01AtanP4 : Rat := ((27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082P01AtanP5 : Rat := ((354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082P01AtanP6 : Rat := ((4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082P01AtanH6_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 6 0 = q11EdgeS005G003082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P01AtanH5_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 5 1 = q11EdgeS005G003082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12879588614453255002441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH6)) = q11EdgeS005G003082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P01AtanDown ^ 2) 5 0 q11EdgeS005G003082P01AtanH6 q11EdgeS005G003082P01AtanH5 q11EdgeS005G003082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e33758d49797e5e9 : q11EdgeS005G003082P01AtanH4 = N3.frac (13182267718230841626745967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanH4_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 4 2 = q11EdgeS005G003082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH4 = N3.frac (13182267718230841626745967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e33758d49797e5e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12879588614453255002441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12879588614453255002441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH5) = N3.frac (-12879588614453255002441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12879588614453255002441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182267718230841626745967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH5)) = N3.frac (13182267718230841626745967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182267718230841626745967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182267718230841626745967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH5)) = q11EdgeS005G003082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P01AtanDown ^ 2) 4 1 q11EdgeS005G003082P01AtanH5 q11EdgeS005G003082P01AtanH4 q11EdgeS005G003082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f03c277a642a18ea : q11EdgeS005G003082P01AtanH3 = N3.frac (143500186799244584444380843828454555186153018416495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanH3_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 3 3 = q11EdgeS005G003082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH3 = N3.frac (143500186799244584444380843828454555186153018416495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f03c277a642a18ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P01AtanH4 = N3.frac (13182267718230841626745967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e33758d49797e5e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12879588614453255002441 : Int) * (13182267718230841626745967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-169782185216400636826279230065351965683471905447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH4) = N3.frac (-169782185216400636826279230065351965683471905447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-169782185216400636826279230065351965683471905447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143500186799244584444380843828454555186153018416495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH4)) = N3.frac (143500186799244584444380843828454555186153018416495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143500186799244584444380843828454555186153018416495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143500186799244584444380843828454555186153018416495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH4)) = q11EdgeS005G003082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P01AtanDown ^ 2) 3 2 q11EdgeS005G003082P01AtanH4 q11EdgeS005G003082P01AtanH3 q11EdgeS005G003082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f91b026c4314086 : q11EdgeS005G003082P01AtanH2 = N3.frac (173597699861580430177940035007440383546785040879504149234496372528555311899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanH2_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 2 4 = q11EdgeS005G003082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH2 = N3.frac (173597699861580430177940035007440383546785040879504149234496372528555311899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f91b026c4314086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P01AtanH3 = N3.frac (143500186799244584444380843828454555186153018416495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f03c277a642a18ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12879588614453255002441 : Int) * (143500186799244584444380843828454555186153018416495 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-264031910295923690161283513221709904027172982236425523908528279882809185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH3) = N3.frac (-264031910295923690161283513221709904027172982236425523908528279882809185) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-264031910295923690161283513221709904027172982236425523908528279882809185 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173597699861580430177940035007440383546785040879504149234496372528555311899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH3)) = N3.frac (173597699861580430177940035007440383546785040879504149234496372528555311899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173597699861580430177940035007440383546785040879504149234496372528555311899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173597699861580430177940035007440383546785040879504149234496372528555311899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH3)) = q11EdgeS005G003082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P01AtanDown ^ 2) 2 3 q11EdgeS005G003082P01AtanH3 q11EdgeS005G003082P01AtanH2 q11EdgeS005G003082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9126beb25a5edfcf : q11EdgeS005G003082P01AtanH1 = N3.frac (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanH1_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 1 5 = q11EdgeS005G003082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH1 = N3.frac (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9126beb25a5edfcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P01AtanH2 = N3.frac (173597699861580430177940035007440383546785040879504149234496372528555311899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f91b026c4314086
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12879588614453255002441 : Int) * (173597699861580430177940035007440383546785040879504149234496372528555311899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2235866958632484710439531092099010609844614565314846216387918233591234666615415101222984761345459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH2) = N3.frac (-2235866958632484710439531092099010609844614565314846216387918233591234666615415101222984761345459) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2235866958632484710439531092099010609844614565314846216387918233591234666615415101222984761345459 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH2)) = N3.frac (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH2)) = q11EdgeS005G003082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P01AtanDown ^ 2) 1 4 q11EdgeS005G003082P01AtanH2 q11EdgeS005G003082P01AtanH1 q11EdgeS005G003082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e36848938999ad5 : q11EdgeS005G003082P01AtanH0 = N3.frac (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanH0_exact : hsum (-q11EdgeS005G003082P01AtanDown ^ 2) 0 6 = q11EdgeS005G003082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge8 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (-12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P01AtanH0 = N3.frac (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e36848938999ad5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P01AtanH1 = N3.frac (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9126beb25a5edfcf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12879588614453255002441 : Int) * (350201993968317678884739050425877088299601631623532860824873947057075020087190275652565759583189581 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4510457614273171859329746189045864249885450737141078078815745106127764191005669004542246929437645069478822346678720767221 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH1) = N3.frac (-4510457614273171859329746189045864249885450737141078078815745106127764191005669004542246929437645069478822346678720767221) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4510457614273171859329746189045864249885450737141078078815745106127764191005669004542246929437645069478822346678720767221 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH1)) = N3.frac (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P01AtanDown ^ 2)) * q11EdgeS005G003082P01AtanH1)) = q11EdgeS005G003082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P01AtanDown ^ 2) 0 5 q11EdgeS005G003082P01AtanH1 q11EdgeS005G003082P01AtanH0 q11EdgeS005G003082P01AtanH1_exact hBridge33
theorem q11EdgeS005G003082P01AtanP0_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e21a16e39edf6f4 : q11EdgeS005G003082P01AtanP1 = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanP1_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP1 = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e21a16e39edf6f4
  have hBridge2 : q11EdgeS005G003082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge10 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12879588614453255002441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P01AtanP0 * (q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12879588614453255002441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12879588614453255002441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P01AtanP0 * (q11EdgeS005G003082P01AtanDown ^ 2)) = q11EdgeS005G003082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01AtanDown ^ 2) 0 q11EdgeS005G003082P01AtanP0 q11EdgeS005G003082P01AtanP1 q11EdgeS005G003082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_974ba7e71f764c42 : q11EdgeS005G003082P01AtanP2 = N3.frac (165883802877553916933560731710785790915958481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanP2_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP2 = N3.frac (165883802877553916933560731710785790915958481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_974ba7e71f764c42
  have hBridge2 : q11EdgeS005G003082P01AtanP1 = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e21a16e39edf6f4
  have hBridge3 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge10 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12879588614453255002441 : Int) * (12879588614453255002441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (165883802877553916933560731710785790915958481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P01AtanP1 * (q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (165883802877553916933560731710785790915958481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165883802877553916933560731710785790915958481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (165883802877553916933560731710785790915958481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P01AtanP1 * (q11EdgeS005G003082P01AtanDown ^ 2)) = q11EdgeS005G003082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01AtanDown ^ 2) 1 q11EdgeS005G003082P01AtanP1 q11EdgeS005G003082P01AtanP2 q11EdgeS005G003082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8d5e94bb11d2e80 : q11EdgeS005G003082P01AtanP3 = N3.frac (2136515138863951528186778658063575594360557442551976210931509652121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanP3_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP3 = N3.frac (2136515138863951528186778658063575594360557442551976210931509652121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8d5e94bb11d2e80
  have hBridge2 : q11EdgeS005G003082P01AtanP2 = N3.frac (165883802877553916933560731710785790915958481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_974ba7e71f764c42
  have hBridge3 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge10 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165883802877553916933560731710785790915958481 : Int) * (12879588614453255002441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2136515138863951528186778658063575594360557442551976210931509652121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P01AtanP2 * (q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (2136515138863951528186778658063575594360557442551976210931509652121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2136515138863951528186778658063575594360557442551976210931509652121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2136515138863951528186778658063575594360557442551976210931509652121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P01AtanP2 * (q11EdgeS005G003082P01AtanDown ^ 2)) = q11EdgeS005G003082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01AtanDown ^ 2) 2 q11EdgeS005G003082P01AtanP2 q11EdgeS005G003082P01AtanP3 q11EdgeS005G003082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6d6ed82cba0dfff : q11EdgeS005G003082P01AtanP4 = N3.frac (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanP4_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP4 = N3.frac (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6d6ed82cba0dfff
  have hBridge2 : q11EdgeS005G003082P01AtanP3 = N3.frac (2136515138863951528186778658063575594360557442551976210931509652121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8d5e94bb11d2e80
  have hBridge3 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge10 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2136515138863951528186778658063575594360557442551976210931509652121 : Int) * (12879588614453255002441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P01AtanP3 * (q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P01AtanP3 * (q11EdgeS005G003082P01AtanDown ^ 2)) = q11EdgeS005G003082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01AtanDown ^ 2) 3 q11EdgeS005G003082P01AtanP3 q11EdgeS005G003082P01AtanP4 q11EdgeS005G003082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b2f702f655f37a8 : q11EdgeS005G003082P01AtanP5 = N3.frac (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanP5_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP5 = N3.frac (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b2f702f655f37a8
  have hBridge2 : q11EdgeS005G003082P01AtanP4 = N3.frac (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6d6ed82cba0dfff
  have hBridge3 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge10 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27517436057119165171963348273609031554219050908140474398970350744043867888549918915827361 : Int) * (12879588614453255002441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P01AtanP4 * (q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P01AtanP4 * (q11EdgeS005G003082P01AtanDown ^ 2)) = q11EdgeS005G003082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01AtanDown ^ 2) 4 q11EdgeS005G003082P01AtanP4 q11EdgeS005G003082P01AtanP5 q11EdgeS005G003082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cec5cec68b10152c : q11EdgeS005G003082P01AtanP6 = N3.frac (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanP6_exact : (q11EdgeS005G003082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P01AtanP6 = N3.frac (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cec5cec68b10152c
  have hBridge2 : q11EdgeS005G003082P01AtanP5 = N3.frac (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b2f702f655f37a8
  have hBridge3 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113488275229 : Int) * (113488275229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12879588614453255002441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P01AtanDown ^ 2) = (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanDown) := pow_two q11EdgeS005G003082P01AtanDown
  have hBridge10 : (q11EdgeS005G003082P01AtanDown ^ 2) = N3.frac (12879588614453255002441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354413256140217468937244101075537569099803606471359615924754936757050033508265986144949078139411336583589588201 : Int) * (12879588614453255002441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P01AtanP5 * (q11EdgeS005G003082P01AtanDown ^ 2)) = N3.frac (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P01AtanP5 * (q11EdgeS005G003082P01AtanDown ^ 2)) = q11EdgeS005G003082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P01AtanDown ^ 2) 5 q11EdgeS005G003082P01AtanP5 q11EdgeS005G003082P01AtanP6 q11EdgeS005G003082P01AtanP5_exact hBridge19
def q11EdgeS005G003082P01AtanSeries : QI := ⟨((2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293 : Rat) / (6435 * 2 ^ 520)), ((2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G003082P01AtanShifted : QI := ⟨((1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G003082P01AtanPositive : QI := ⟨((1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G003082P01AtanValue : QI := ⟨((205156189635 : Rat) / 274877906944), ((410312379271 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_027a20e169038531 : q11EdgeS005G003082P01AtanSeries.lo = N3.frac (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4630b07b613a82ca : q11EdgeS005G003082P01AtanSeries.hi = N3.frac (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanSeries_exact : atser q11EdgeS005G003082P01AtanRatio = q11EdgeS005G003082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P01AtanRatio q11EdgeS005G003082P01AtanDown q11EdgeS005G003082P01AtanUp q11EdgeS005G003082P01AtanH0 q11EdgeS005G003082P01AtanP6 q11EdgeS005G003082P01AtanSeries
    q11EdgeS005G003082P01AtanDown_exact q11EdgeS005G003082P01AtanUp_exact q11EdgeS005G003082P01AtanH0_exact q11EdgeS005G003082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P01AtanDown = N3.frac (113488275229) (1099511627776) := by simp only [q11EdgeS005G003082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P01AtanUp = N3.frac (56744137615) (549755813888) := by simp only [q11EdgeS005G003082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P01AtanH0 = N3.frac (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e36848938999ad5
  have hBridge7 : q11EdgeS005G003082P01AtanP6 = N3.frac (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cec5cec68b10152c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113488275229 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (113488275229 : Int) * (1273703232038746580020350243952445013543318916713324560772360636381492808707330722337132202944230581491293247779831288453899 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (144550382957680122665531980906652372484492809734083905844539200717708446516461796726523837574293924369922601371186786459241779590167871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanH0) = N3.frac (144550382957680122665531980906652372484492809734083905844539200717708446516461796726523837574293924369922601371186786459241779590167871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113488275229 : Int) * (4564696938594850081684984831872580245615874391152378716187683470308955317133524583597716131757964721916421704544046314814586439798641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) = N3.frac (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) / (13 : Rat)) = N3.frac (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((144550382957680122665531980906652372484492809734083905844539200717708446516461796726523837574293924369922601371186786459241779590167871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanH0) - ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) / (13 : Rat))) = N3.frac (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((144550382957680122665531980906652372484492809734083905844539200717708446516461796726523837574293924369922601371186786459241779590167871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (518039582504226058592258690676245678372842773514593958220749499298356570694312417286175227376761127973723314740124048129000965983679409148163789 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2271758972505642003377800947860020367438320696509109572530967929112804589946301891566649655232644270272502881129281216116874525826364843843933438540682567202403 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanH0) + ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) / (13 : Rat))) = N3.frac (2271758972505642003377800947860020367438320696509109572530967929112804589946301891566649655232644270272502881129281216116874525826364843843933438540682567202403) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((56744137615 : Int) * 1099511627776 - (113488275229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082P01AtanUp - q11EdgeS005G003082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2271758972505642003377800947860020367438320696509109572530967929112804589946301891566649655232644270272502881129281216116874525826364843843933438540682567202403 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanH0) + ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P01AtanUp - q11EdgeS005G003082P01AtanDown)) = N3.frac (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082P01AtanSeries.lo = N3.frac (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_027a20e169038531
  have hBridge52 : q11EdgeS005G003082P01AtanSeries.hi = N3.frac (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4630b07b613a82ca
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanH0) - ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) / (13 : Rat))) = q11EdgeS005G003082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanH0) + ((q11EdgeS005G003082P01AtanDown * q11EdgeS005G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P01AtanUp - q11EdgeS005G003082P01AtanDown)) = q11EdgeS005G003082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6c7b1c3c8f9183b2 : q11EdgeS005G003082P01AtanShifted.lo = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b27ba20e04a777d : q11EdgeS005G003082P01AtanShifted.hi = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanShifted_exact : atanS q11EdgeS005G003082P01AtanReduced = q11EdgeS005G003082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P01AtanReduced q11EdgeS005G003082P01AtanRatio q11EdgeS005G003082P01AtanIndex q11EdgeS005G003082P01AtanSeries q11EdgeS005G003082P01AtanShifted
    q11EdgeS005G003082P01AtanIndex_exact q11EdgeS005G003082P01AtanRatio_exact q11EdgeS005G003082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P01AtanSeries.lo = N3.frac (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_027a20e169038531
  have hBridge9 : q11EdgeS005G003082P01AtanSeries.hi = N3.frac (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4630b07b613a82ca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2271758972505129144191121764062014031334551213287520458185188481094166047941996518561662285939530956797399887612587230035281803018717132887609595925625885051293 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G003082P01AtanSeries.lo) = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2271758972525730455299084357868960945612039721686601801579017018468583264981491158705954846998118440045716451963694702418640777444697051567429658656628544484963 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G003082P01AtanSeries.hi) = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P01AtanShifted.lo = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c7b1c3c8f9183b2
  have hBridge21 : q11EdgeS005G003082P01AtanShifted.hi = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b27ba20e04a777d
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G003082P01AtanSeries.lo) = q11EdgeS005G003082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G003082P01AtanSeries.hi) = q11EdgeS005G003082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4e98f4d3e82f3344 : q11EdgeS005G003082P01AtanPositive.lo = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b1a5d45d94967c9 : q11EdgeS005G003082P01AtanPositive.hi = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P01AtanPositive_exact : atanP q11EdgeS005G003082P01AtanMagnitude = q11EdgeS005G003082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P01AtanMagnitude q11EdgeS005G003082P01AtanReduced q11EdgeS005G003082P01AtanShifted q11EdgeS005G003082P01AtanPositive
    q11EdgeS005G003082P01AtanReduced_exact q11EdgeS005G003082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P01AtanMagnitude = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4237454124053929767887 : Int) * 1 ≤ (1 : Int) * 4581977695525000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P01AtanShifted.lo = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c7b1c3c8f9183b2
  have hBridge10 : q11EdgeS005G003082P01AtanShifted.hi = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b27ba20e04a777d
  have hBridge11 : q11EdgeS005G003082P01AtanPositive.lo = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e98f4d3e82f3344
  have hBridge12 : q11EdgeS005G003082P01AtanPositive.hi = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b1a5d45d94967c9
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P01AtanShifted.lo = q11EdgeS005G003082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P01AtanShifted.hi = q11EdgeS005G003082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P01AtanValue_exact : atanI q11EdgeS005G003082P01AtanArgument = q11EdgeS005G003082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P01AtanArgument q11EdgeS005G003082P01AtanMagnitude q11EdgeS005G003082P01AtanPositive q11EdgeS005G003082P01AtanValue
    q11EdgeS005G003082P01AtanMagnitude_exact q11EdgeS005G003082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P01AtanArgument = N3.frac (4237454124053929767887) (4581977695525000000000) := by simp only [q11EdgeS005G003082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4581977695525000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4581977695525000000000 ≤ (4237454124053929767887 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P01AtanPositive.lo = N3.frac (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e98f4d3e82f3344
  have hBridge10 : q11EdgeS005G003082P01AtanPositive.hi = N3.frac (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b1a5d45d94967c9
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (820624758540 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 765211231395602722135217128426702740271856181646885094699651038922676455922189717573596396868211351953051926468561445694701435770058141334476655612533484707397055721622208512 rfl
  have hInt13 : (1572139836058892731521106440273105073803620684031060444976419298089355627955334624930970119107611594086058598928544763472837004697108831738454381664287099626461392949483885837 : Int) * 1099511627776 < ((820624758540 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1341215624785564571218270441481857314179552974981827097332846956447185642064218358493787907543507973173543654767523459999729868817219109095340251891229971292602944278377791487 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P01AtanPositive.lo) = N3.frac (820624758540) 1099511627776 := root129_rdn_cert (820624758540 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((820624758542 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 818988417164774726583883814932186927884702359017008219760670503713596505110527278492836931555413150135426254678557821564038608953308716092412675420667004322506442074245562367 rfl
  have hInt17 : (1572139836060857425652008738273289814922570838738027391203530441721541402014079181961096885908603552856431075505820583481496217315734664137875549298048672248296811358452493043 : Int) * 1099511627776 ≤ (820624758542 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1287438439016392566769603754976373126566706797611703972271827491656265592875880797574547372856306174991169326557527084130392695633968534337404232083096451677493557925754437632 rfl
  have hBridge18 : (rup q11EdgeS005G003082P01AtanPositive.hi) = N3.frac (820624758542) 1099511627776 := root129_rup_cert (820624758542 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P01AtanValue.lo = N3.frac (205156189635) (274877906944) := by simp only [q11EdgeS005G003082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P01AtanValue.hi = N3.frac (410312379271) (549755813888) := by simp only [q11EdgeS005G003082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (820624758540 : Int) * 274877906944 = (205156189635 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P01AtanPositive.lo) = q11EdgeS005G003082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (820624758542 : Int) * 549755813888 = (410312379271 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P01AtanPositive.hi) = q11EdgeS005G003082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P01 : EV := ⟨⟨((32213555947 : Rat) / 137438953472), ((257708447581 : Rat) / 1099511627776)⟩, ⟨((230799732189 : Rat) / 549755813888), ((461599464379 : Rat) / 1099511627776)⟩, ⟨((205156189635 : Rat) / 274877906944), ((410312379271 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G003082P01AtU_exact : edge q11EdgeS005G003082P01U q11EdgeS005G003082Y = q11EdgeS005G003082P01 := by
  refine q11Edge082_exact q11EdgeS005G003082P01U q11EdgeS005G003082Y q11EdgeS005G003082P01LogArgument q11EdgeS005G003082P01AtanArgument q11EdgeS005G003082P01LogValue q11EdgeS005G003082P01AtanValue q11EdgeS005G003082P01
    q11EdgeS005G003082P01LogArgument_exact q11EdgeS005G003082P01AtanArgument_exact q11EdgeS005G003082P01LogValue_exact q11EdgeS005G003082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P01U = N3.frac (4237454124053929767887) (4101382094337529002500) := by simp only [q11EdgeS005G003082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (4101382094337529002500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 4101382094337529002500 ≤ (4237454124053929767887 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P01LogValue.lo = N3.frac (230799732189) (274877906944) := by simp only [q11EdgeS005G003082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P01LogValue.hi = N3.frac (461599464379) (549755813888) := by simp only [q11EdgeS005G003082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (230799732189 : Int) * (549755813888 : Int) = (230799732189 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) = N3.frac (230799732189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (461599464379 : Int) * (1099511627776 : Int) = (461599464379 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) = N3.frac (461599464379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P01AtanValue.lo = N3.frac (205156189635) (274877906944) := by simp only [q11EdgeS005G003082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P01AtanValue.hi = N3.frac (410312379271) (549755813888) := by simp only [q11EdgeS005G003082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((230799732189 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-318956081699 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) - (1 : Rat)) = N3.frac (-318956081699) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4237454124053929767887 : Int) * (-318956081699 : Int) * (2254758651338198252952192286720000 : Int) = (-1351561763787509704128174078600013 : Int) * 4101382094337529002500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1351561763787509704128174078600013) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3523060392715934770237800448 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (205156189635 : Int) * (3523060392715934770237800448 : Int) = (2937565890645209971510546875 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.lo) = N3.frac (2937565890645209971510546875) (3523060392715934770237800448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3523060392715934770237800448 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1351561763787509704128174078600013 : Int) * 3523060392715934770237800448 + (2937565890645209971510546875 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (528480406225424677638575921399987 : Int) * 2254758651338198252952192286720000 * 3523060392715934770237800448 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.lo)) = N3.frac (528480406225424677638575921399987) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((461599464379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-637912163397 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) - (1 : Rat)) = N3.frac (-637912163397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4101382094337529002500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4509517302676396505904384573440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4237454124053929767887 : Int) * (-637912163397 : Int) * (4509517302676396505904384573440000 : Int) = (-2703123527570781954132294227432139 : Int) * 4101382094337529002500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) - (1 : Rat))) = N3.frac (-2703123527570781954132294227432139) (4509517302676396505904384573440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (410312379271 : Int) * (7046120785431869540475600896 : Int) = (5875131781304738623319609375 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.hi) = N3.frac (5875131781304738623319609375) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4509517302676396505904384573440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4509517302676396505904384573440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2703123527570781954132294227432139 : Int) * 7046120785431869540475600896 + (5875131781304738623319609375 : Int) * 4509517302676396505904384573440000) * (4509517302676396505904384573440000 : Int) = (1056960812464250764792255772567861 : Int) * 4509517302676396505904384573440000 * 7046120785431869540475600896 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.hi)) = N3.frac (1056960812464250764792255772567861) (4509517302676396505904384573440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt79 : (257708447576 : Int) * 2254758651338198252952192286720000 ≤ (528480406225424677638575921399987 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (528480406225424677638575921399987 : Int) * 1099511627776 < ((257708447576 : Int)+1) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.lo))) = N3.frac (257708447576) 1099511627776 := root129_rdn_cert (257708447576 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4509517302676396505904384573440000 : Nat) := by decide +kernel
  have hInt83 : ((257708447581 : Int)-1) * 4509517302676396505904384573440000 < (1056960812464250764792255772567861 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1056960812464250764792255772567861 : Int) * 1099511627776 ≤ (257708447581 : Int) * 4509517302676396505904384573440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.hi))) = N3.frac (257708447581) 1099511627776 := root129_rup_cert (257708447581 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P01.g.lo = N3.frac (32213555947) (137438953472) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (257708447576 : Int) * 137438953472 = (32213555947 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.lo))) = q11EdgeS005G003082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P01.g.hi = N3.frac (257708447581) (1099511627776) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (257708447581 : Int) * 1099511627776 = (257708447581 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P01AtanValue.hi))) = q11EdgeS005G003082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P01.l.lo = N3.frac (230799732189) (549755813888) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (230799732189 : Int) * 549755813888 = (230799732189 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.lo) = q11EdgeS005G003082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P01.l.hi = N3.frac (461599464379) (1099511627776) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (461599464379 : Int) * 1099511627776 = (461599464379 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P01LogValue.hi) = q11EdgeS005G003082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P01.a.lo = N3.frac (205156189635) (274877906944) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (205156189635 : Int) * 274877906944 = (205156189635 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P01AtanValue.lo = q11EdgeS005G003082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P01.a.hi = N3.frac (410312379271) (549755813888) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (410312379271 : Int) * 549755813888 = (410312379271 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P01AtanValue.hi = q11EdgeS005G003082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P01_exact : edge (q11EdgeS005G003082X - pinnedEdge 1) q11EdgeS005G003082Y = q11EdgeS005G003082P01 := by
  rw [q11EdgeS005G003082P01U_exact]
  exact q11EdgeS005G003082P01AtU_exact

end Li2Lean.P0.Q11Data
end
