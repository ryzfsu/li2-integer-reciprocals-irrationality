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

def q11EdgeS005G003082E2U : Rat := ((-4854583558489109722351 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082E2LogArgument : Rat := ((107545059935507145816707947730214272308967201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082E2AtanArgument : Rat := ((-4854583558489109722351 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082E2U_exact : q11EdgeS005G003082X - 2 = q11EdgeS005G003082E2U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 1 - (2 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (-4854583558489109722351 : Int) * 8202764188675058005000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - (2 : Rat)) = N3.frac (-4854583558489109722351) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082E2U = N3.frac (-4854583558489109722351) (8202764188675058005000) := by simp only [q11EdgeS005G003082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4854583558489109722351 : Int) * 8202764188675058005000 = (-4854583558489109722351 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - (2 : Rat)) = q11EdgeS005G003082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082E2LogArgument_exact : q11EdgeS005G003082E2U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082E2LogArgument := by
  have hBridge1 : q11EdgeS005G003082E2U = N3.frac (-4854583558489109722351) (8202764188675058005000) := by simp only [q11EdgeS005G003082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4854583558489109722351 : Int) * (-4854583558489109722351 : Int) * (67285340335009982600929153190114580025000000 : Int) = (23566981526352787396605447730214272308967201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2U * q11EdgeS005G003082E2U) = N3.frac (23566981526352787396605447730214272308967201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2U ^ 2) = (q11EdgeS005G003082E2U * q11EdgeS005G003082E2U) := pow_two q11EdgeS005G003082E2U
  have hBridge8 : (q11EdgeS005G003082E2U ^ 2) = N3.frac (23566981526352787396605447730214272308967201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((23566981526352787396605447730214272308967201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (107545059935507145816707947730214272308967201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082E2U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (107545059935507145816707947730214272308967201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082E2LogArgument = N3.frac (107545059935507145816707947730214272308967201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (107545059935507145816707947730214272308967201 : Int) * 67285340335009982600929153190114580025000000 = (107545059935507145816707947730214272308967201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082E2U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082E2AtanArgument_exact : q11EdgeS005G003082E2U / q11EdgeS005G003082Y = q11EdgeS005G003082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G003082E2U = N3.frac (-4854583558489109722351) (8202764188675058005000) := by simp only [q11EdgeS005G003082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4854583558489109722351 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (-4854583558489109722351 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2U / q11EdgeS005G003082Y) = N3.frac (-4854583558489109722351) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082E2AtanArgument = N3.frac (-4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4854583558489109722351 : Int) * 9163955391050000000000 = (-4854583558489109722351 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082E2U / q11EdgeS005G003082Y) = q11EdgeS005G003082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082E2LogK : Int := 1
def q11EdgeS005G003082E2LogDown : Rat := ((878698415733 : Rat) / 1099511627776)
def q11EdgeS005G003082E2LogUp : Rat := ((439349207867 : Rat) / 549755813888)
def q11EdgeS005G003082E2LogY : Rat := ((-220813212043 : Rat) / 1978210043509)
theorem q11EdgeS005G003082E2LogK_exact : logRed q11EdgeS005G003082E2LogArgument = q11EdgeS005G003082E2LogK := by
  have hBridge1 : q11EdgeS005G003082E2LogArgument = N3.frac (107545059935507145816707947730214272308967201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-30262366807791871326592504505227454581127199 : Int) * 107545059935507145816707947730214272308967201 + (48369645392740302688808738627955205071684244 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082E2LogArgument.num = (107545059935507145816707947730214272308967201 : Int) ∧ q11EdgeS005G003082E2LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-30262366807791871326592504505227454581127199) (48369645392740302688808738627955205071684244) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 107545059935507145816707947730214272308967201 := by decide +kernel
  have hInt6 : (107545059935507145816707947730214272308967201 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 107545059935507145816707947730214272308967201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (107545059935507145816707947730214272308967201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (107545059935507145816707947730214272308967201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082E2LogArgument / pow2z (1 : Int)) = N3.frac (107545059935507145816707947730214272308967201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (107545059935507145816707947730214272308967201 : Int) * 3 ≤ (4 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 134570680670019965201858306380229160050000000 ≤ (107545059935507145816707947730214272308967201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 107545059935507145816707947730214272308967201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082E2LogDown_exact : rdn (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK) = q11EdgeS005G003082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G003082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogArgument = N3.frac (107545059935507145816707947730214272308967201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107545059935507145816707947730214272308967201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (107545059935507145816707947730214272308967201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK) = N3.frac (107545059935507145816707947730214272308967201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : (878698415733 : Int) * 134570680670019965201858306380229160050000000 ≤ (107545059935507145816707947730214272308967201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (107545059935507145816707947730214272308967201 : Int) * 1099511627776 < ((878698415733 : Int)+1) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK)) = N3.frac (878698415733) 1099511627776 := root129_rdn_cert (878698415733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082E2LogDown = N3.frac (878698415733) (1099511627776) := by simp only [q11EdgeS005G003082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (878698415733 : Int) * 1099511627776 = (878698415733 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK)) = q11EdgeS005G003082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082E2LogUp_exact : rup (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK) = q11EdgeS005G003082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G003082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogArgument = N3.frac (107545059935507145816707947730214272308967201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107545059935507145816707947730214272308967201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (107545059935507145816707947730214272308967201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK) = N3.frac (107545059935507145816707947730214272308967201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : ((878698415734 : Int)-1) * 134570680670019965201858306380229160050000000 < (107545059935507145816707947730214272308967201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (107545059935507145816707947730214272308967201 : Int) * 1099511627776 ≤ (878698415734 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK)) = N3.frac (878698415734) 1099511627776 := root129_rup_cert (878698415734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082E2LogUp = N3.frac (439349207867) (549755813888) := by simp only [q11EdgeS005G003082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (878698415734 : Int) * 549755813888 = (439349207867 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082E2LogArgument / pow2z q11EdgeS005G003082E2LogK)) = q11EdgeS005G003082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082E2LogY_exact : logCoordinate q11EdgeS005G003082E2LogDown = q11EdgeS005G003082E2LogY := by
  have hBridge1 : q11EdgeS005G003082E2LogDown = N3.frac (878698415733) (1099511627776) := by simp only [q11EdgeS005G003082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((878698415733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-220813212043 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082E2LogDown - (1 : Rat)) = N3.frac (-220813212043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((878698415733 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1978210043509 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082E2LogDown + (1 : Rat)) = N3.frac (1978210043509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-220813212043 : Int) * 1099511627776 * (1978210043509 : Int) = (-220813212043 : Int) * 1099511627776 * (1978210043509 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082E2LogDown - (1 : Rat)) / (q11EdgeS005G003082E2LogDown + (1 : Rat))) = N3.frac (-220813212043) (1978210043509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082E2LogDown = ((q11EdgeS005G003082E2LogDown - (1 : Rat)) / (q11EdgeS005G003082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082E2LogDown = N3.frac (-220813212043) (1978210043509) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-220813212043 : Int) * 1978210043509 = (-220813212043 : Int) * 1978210043509 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082E2LogDown = q11EdgeS005G003082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082E2LogH0 : Rat := ((456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164 : Rat) / 454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495)
def q11EdgeS005G003082E2LogH1 : Rat := ((38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181 : Rat) / 116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895)
def q11EdgeS005G003082E2LogH2 : Rat := ((5986253743779120920241717498121778352475426437012892558204347195651686721184 : Rat) / 29664676306459579419964483010319438825933900665780289406308079583068354868295)
def q11EdgeS005G003082E2LogH3 : Rat := ((218704473061042141893586228660770228272576352868745 : Rat) / 1516089376223069670979527849198680414944685914903539)
def q11EdgeS005G003082E2LogH4 : Rat := ((43485291010153398325468532 : Rat) / 387418182647748087630275019)
def q11EdgeS005G003082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082E2LogP1 : Rat := ((48758474612746880233849 : Rat) / 3913314976239879673033081)
def q11EdgeS005G003082E2LogP2 : Rat := ((2377388846561882032385220009166890336925354801 : Rat) / 15314034103263330009894220698976569847926120352561)
def q11EdgeS005G003082E2LogP3 : Rat := ((115917853719715113300663854452995654275660919182161759605428174859049 : Rat) / 59928639002948645292857541434988765304916971041980382639006221379936070441)
def q11EdgeS005G003082E2LogP4 : Rat := ((5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601 : Rat) / 234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721)
def q11EdgeS005G003082E2LogP5 : Rat := ((275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249 : Rat) / 917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401)
def q11EdgeS005G003082E2LogP6 : Rat := ((13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401 : Rat) / 3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481)
theorem q11EdgeS005G003082E2LogH6_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 6 0 = q11EdgeS005G003082E2LogH6 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082E2LogH5_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 5 1 = q11EdgeS005G003082E2LogH5 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (48758474612746880233849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3913314976239879673033081 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH6)) = q11EdgeS005G003082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 5 0 q11EdgeS005G003082E2LogH6 q11EdgeS005G003082E2LogH5 q11EdgeS005G003082E2LogH6_exact hBridge32
theorem q11EdgeS005G003082E2LogH4_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 4 2 = q11EdgeS005G003082E2LogH4 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH4 = N3.frac (43485291010153398325468532) (387418182647748087630275019) := by simp only [q11EdgeS005G003082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43046464738638676403363891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (48758474612746880233849 : Int) * (1 : Int) * (43046464738638676403363891 : Int) = (48758474612746880233849 : Int) * 3913314976239879673033081 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH5) = N3.frac (48758474612746880233849) (43046464738638676403363891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43046464738638676403363891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (387418182647748087630275019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43046464738638676403363891 + (48758474612746880233849 : Int) * 9) * (387418182647748087630275019 : Int) = (43485291010153398325468532 : Int) * 9 * 43046464738638676403363891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH5)) = N3.frac (43485291010153398325468532) (387418182647748087630275019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387418182647748087630275019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (387418182647748087630275019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43485291010153398325468532 : Int) * 387418182647748087630275019 = (43485291010153398325468532 : Int) * 387418182647748087630275019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH5)) = q11EdgeS005G003082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 4 1 q11EdgeS005G003082E2LogH5 q11EdgeS005G003082E2LogH4 q11EdgeS005G003082E2LogH5_exact hBridge32
theorem q11EdgeS005G003082E2LogH3_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 3 3 = q11EdgeS005G003082E2LogH3 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH3 = N3.frac (218704473061042141893586228660770228272576352868745) (1516089376223069670979527849198680414944685914903539) := by simp only [q11EdgeS005G003082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E2LogH4 = N3.frac (43485291010153398325468532) (387418182647748087630275019) := by simp only [q11EdgeS005G003082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (387418182647748087630275019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1516089376223069670979527849198680414944685914903539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (48758474612746880233849 : Int) * (43485291010153398325468532 : Int) * (1516089376223069670979527849198680414944685914903539 : Int) = (2120276457746474610796535918101597566192650739668 : Int) * 3913314976239879673033081 * 387418182647748087630275019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH4) = N3.frac (2120276457746474610796535918101597566192650739668) (1516089376223069670979527849198680414944685914903539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1516089376223069670979527849198680414944685914903539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1516089376223069670979527849198680414944685914903539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1516089376223069670979527849198680414944685914903539 + (2120276457746474610796535918101597566192650739668 : Int) * 7) * (1516089376223069670979527849198680414944685914903539 : Int) = (218704473061042141893586228660770228272576352868745 : Int) * 7 * 1516089376223069670979527849198680414944685914903539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH4)) = N3.frac (218704473061042141893586228660770228272576352868745) (1516089376223069670979527849198680414944685914903539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1516089376223069670979527849198680414944685914903539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1516089376223069670979527849198680414944685914903539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (218704473061042141893586228660770228272576352868745 : Int) * 1516089376223069670979527849198680414944685914903539 = (218704473061042141893586228660770228272576352868745 : Int) * 1516089376223069670979527849198680414944685914903539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH4)) = q11EdgeS005G003082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 3 2 q11EdgeS005G003082E2LogH4 q11EdgeS005G003082E2LogH3 q11EdgeS005G003082E2LogH4_exact hBridge32
theorem q11EdgeS005G003082E2LogH2_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 2 4 = q11EdgeS005G003082E2LogH2 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH2 = N3.frac (5986253743779120920241717498121778352475426437012892558204347195651686721184) (29664676306459579419964483010319438825933900665780289406308079583068354868295) := by simp only [q11EdgeS005G003082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E2LogH3 = N3.frac (218704473061042141893586228660770228272576352868745) (1516089376223069670979527849198680414944685914903539) := by simp only [q11EdgeS005G003082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1516089376223069670979527849198680414944685914903539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5932935261291915883992896602063887765186780133156057881261615916613670973659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (48758474612746880233849 : Int) * (218704473061042141893586228660770228272576352868745 : Int) * (5932935261291915883992896602063887765186780133156057881261615916613670973659 : Int) = (10663696497441007249764179211578117457729260771366935388546255807603149505 : Int) * 3913314976239879673033081 * 1516089376223069670979527849198680414944685914903539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH3) = N3.frac (10663696497441007249764179211578117457729260771366935388546255807603149505) (5932935261291915883992896602063887765186780133156057881261615916613670973659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5932935261291915883992896602063887765186780133156057881261615916613670973659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29664676306459579419964483010319438825933900665780289406308079583068354868295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5932935261291915883992896602063887765186780133156057881261615916613670973659 + (10663696497441007249764179211578117457729260771366935388546255807603149505 : Int) * 5) * (29664676306459579419964483010319438825933900665780289406308079583068354868295 : Int) = (5986253743779120920241717498121778352475426437012892558204347195651686721184 : Int) * 5 * 5932935261291915883992896602063887765186780133156057881261615916613670973659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH3)) = N3.frac (5986253743779120920241717498121778352475426437012892558204347195651686721184) (29664676306459579419964483010319438825933900665780289406308079583068354868295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29664676306459579419964483010319438825933900665780289406308079583068354868295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29664676306459579419964483010319438825933900665780289406308079583068354868295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5986253743779120920241717498121778352475426437012892558204347195651686721184 : Int) * 29664676306459579419964483010319438825933900665780289406308079583068354868295 = (5986253743779120920241717498121778352475426437012892558204347195651686721184 : Int) * 29664676306459579419964483010319438825933900665780289406308079583068354868295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH3)) = q11EdgeS005G003082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 2 3 q11EdgeS005G003082E2LogH3 q11EdgeS005G003082E2LogH2 q11EdgeS005G003082E2LogH3_exact hBridge32
theorem q11EdgeS005G003082E2LogH1_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 1 5 = q11EdgeS005G003082E2LogH1 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH1 = N3.frac (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181) (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895) := by simp only [q11EdgeS005G003082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E2LogH2 = N3.frac (5986253743779120920241717498121778352475426437012892558204347195651686721184) (29664676306459579419964483010319438825933900665780289406308079583068354868295) := by simp only [q11EdgeS005G003082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29664676306459579419964483010319438825933900665780289406308079583068354868295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (48758474612746880233849 : Int) * (5986253743779120920241717498121778352475426437012892558204347195651686721184 : Int) * (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) = (291880601191515234921317061097360669526066856317143331361192581110115738466844305714877193982157216 : Int) * 3913314976239879673033081 * 29664676306459579419964483010319438825933900665780289406308079583068354868295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH2) = N3.frac (291880601191515234921317061097360669526066856317143331361192581110115738466844305714877193982157216) (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 + (291880601191515234921317061097360669526066856317143331361192581110115738466844305714877193982157216 : Int) * 3) * (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) = (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181 : Int) * 3 * 116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH2)) = N3.frac (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181) (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181 : Int) * 116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 = (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181 : Int) * 116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH2)) = q11EdgeS005G003082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 1 4 q11EdgeS005G003082E2LogH2 q11EdgeS005G003082E2LogH1 q11EdgeS005G003082E2LogH2_exact hBridge32
theorem q11EdgeS005G003082E2LogH0_exact : hsum (q11EdgeS005G003082E2LogY ^ 2) 0 6 = q11EdgeS005G003082E2LogH0 := by
  have hBridge1 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge8 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082E2LogH0 = N3.frac (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164) (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495) := by simp only [q11EdgeS005G003082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082E2LogH1 = N3.frac (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181) (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895) := by simp only [q11EdgeS005G003082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (48758474612746880233849 : Int) * (38987621286317045413532688263848434570980839634672904206841903975368933458225451628735559498959846181 : Int) * (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) = (1900976942700279525482125347007378301564821117890708900189251838103398072463298997569265973076682753030478639959926349580669 : Int) * 3913314976239879673033081 * 116087222055376590535834113608253221704364318335067282626442134182776453159275821969062046914933066895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH1) = N3.frac (1900976942700279525482125347007378301564821117890708900189251838103398072463298997569265973076682753030478639959926349580669) (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 + (1900976942700279525482125347007378301564821117890708900189251838103398072463298997569265973076682753030478639959926349580669 : Int) * 1) * (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) = (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164 : Int) * 1 * 454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH1)) = N3.frac (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164) (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164 : Int) * 454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 = (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164 : Int) * 454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082E2LogY ^ 2) * q11EdgeS005G003082E2LogH1)) = q11EdgeS005G003082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 0 5 q11EdgeS005G003082E2LogH1 q11EdgeS005G003082E2LogH0 q11EdgeS005G003082E2LogH1_exact hBridge32
theorem q11EdgeS005G003082E2LogP0_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082E2LogP0 := by
  have hBridge1 : q11EdgeS005G003082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082E2LogP1_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082E2LogP1 := by
  have hBridge1 : q11EdgeS005G003082E2LogP1 = N3.frac (48758474612746880233849) (3913314976239879673033081) := by simp only [q11EdgeS005G003082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge10 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (48758474612746880233849 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1 * 3913314976239879673033081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogP0 * (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48758474612746880233849 : Int) * 3913314976239879673033081 = (48758474612746880233849 : Int) * 3913314976239879673033081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E2LogP0 * (q11EdgeS005G003082E2LogY ^ 2)) = q11EdgeS005G003082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 0 q11EdgeS005G003082E2LogP0 q11EdgeS005G003082E2LogP1 q11EdgeS005G003082E2LogP0_exact hBridge19
theorem q11EdgeS005G003082E2LogP2_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082E2LogP2 := by
  have hBridge1 : q11EdgeS005G003082E2LogP2 = N3.frac (2377388846561882032385220009166890336925354801) (15314034103263330009894220698976569847926120352561) := by simp only [q11EdgeS005G003082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E2LogP1 = N3.frac (48758474612746880233849) (3913314976239879673033081) := by simp only [q11EdgeS005G003082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge10 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge9.trans hBridge8
  have hInt11 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15314034103263330009894220698976569847926120352561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48758474612746880233849 : Int) * (48758474612746880233849 : Int) * (15314034103263330009894220698976569847926120352561 : Int) = (2377388846561882032385220009166890336925354801 : Int) * 3913314976239879673033081 * 3913314976239879673033081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogP1 * (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (2377388846561882032385220009166890336925354801) (15314034103263330009894220698976569847926120352561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15314034103263330009894220698976569847926120352561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15314034103263330009894220698976569847926120352561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2377388846561882032385220009166890336925354801 : Int) * 15314034103263330009894220698976569847926120352561 = (2377388846561882032385220009166890336925354801 : Int) * 15314034103263330009894220698976569847926120352561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E2LogP1 * (q11EdgeS005G003082E2LogY ^ 2)) = q11EdgeS005G003082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 1 q11EdgeS005G003082E2LogP1 q11EdgeS005G003082E2LogP2 q11EdgeS005G003082E2LogP1_exact hBridge19
theorem q11EdgeS005G003082E2LogP3_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082E2LogP3 := by
  have hBridge1 : q11EdgeS005G003082E2LogP3 = N3.frac (115917853719715113300663854452995654275660919182161759605428174859049) (59928639002948645292857541434988765304916971041980382639006221379936070441) := by simp only [q11EdgeS005G003082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E2LogP2 = N3.frac (2377388846561882032385220009166890336925354801) (15314034103263330009894220698976569847926120352561) := by simp only [q11EdgeS005G003082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge10 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge9.trans hBridge8
  have hInt11 : (15314034103263330009894220698976569847926120352561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (59928639002948645292857541434988765304916971041980382639006221379936070441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2377388846561882032385220009166890336925354801 : Int) * (48758474612746880233849 : Int) * (59928639002948645292857541434988765304916971041980382639006221379936070441 : Int) = (115917853719715113300663854452995654275660919182161759605428174859049 : Int) * 15314034103263330009894220698976569847926120352561 * 3913314976239879673033081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogP2 * (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (115917853719715113300663854452995654275660919182161759605428174859049) (59928639002948645292857541434988765304916971041980382639006221379936070441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59928639002948645292857541434988765304916971041980382639006221379936070441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59928639002948645292857541434988765304916971041980382639006221379936070441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (115917853719715113300663854452995654275660919182161759605428174859049 : Int) * 59928639002948645292857541434988765304916971041980382639006221379936070441 = (115917853719715113300663854452995654275660919182161759605428174859049 : Int) * 59928639002948645292857541434988765304916971041980382639006221379936070441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E2LogP2 * (q11EdgeS005G003082E2LogY ^ 2)) = q11EdgeS005G003082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 2 q11EdgeS005G003082E2LogP2 q11EdgeS005G003082E2LogP3 q11EdgeS005G003082E2LogP2_exact hBridge19
theorem q11EdgeS005G003082E2LogP4_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082E2LogP4 := by
  have hBridge1 : q11EdgeS005G003082E2LogP4 = N3.frac (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601) (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721) := by simp only [q11EdgeS005G003082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E2LogP3 = N3.frac (115917853719715113300663854452995654275660919182161759605428174859049) (59928639002948645292857541434988765304916971041980382639006221379936070441) := by simp only [q11EdgeS005G003082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge10 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge9.trans hBridge8
  have hInt11 : (59928639002948645292857541434988765304916971041980382639006221379936070441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (115917853719715113300663854452995654275660919182161759605428174859049 : Int) * (48758474612746880233849 : Int) * (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 : Int) = (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601 : Int) * 59928639002948645292857541434988765304916971041980382639006221379936070441 * 3913314976239879673033081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogP3 * (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601) (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601 : Int) * 234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 = (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601 : Int) * 234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E2LogP3 * (q11EdgeS005G003082E2LogY ^ 2)) = q11EdgeS005G003082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 3 q11EdgeS005G003082E2LogP3 q11EdgeS005G003082E2LogP4 q11EdgeS005G003082E2LogP3_exact hBridge19
theorem q11EdgeS005G003082E2LogP5_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082E2LogP5 := by
  have hBridge1 : q11EdgeS005G003082E2LogP5 = N3.frac (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249) (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401) := by simp only [q11EdgeS005G003082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E2LogP4 = N3.frac (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601) (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721) := by simp only [q11EdgeS005G003082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge10 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge9.trans hBridge8
  have hInt11 : (234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5651977727756835869436577068416111106206937271708004343026320066097884862172487779733749601 : Int) * (48758474612746880233849 : Int) * (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 : Int) = (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249 : Int) * 234519640515912304112796189107582266069422865323368247730186129662174652847021862563761710939258721 * 3913314976239879673033081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogP4 * (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249) (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249 : Int) * 917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 = (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249 : Int) * 917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E2LogP4 * (q11EdgeS005G003082E2LogY ^ 2)) = q11EdgeS005G003082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 4 q11EdgeS005G003082E2LogP4 q11EdgeS005G003082E2LogP5 q11EdgeS005G003082E2LogP4_exact hBridge19
theorem q11EdgeS005G003082E2LogP6_exact : (q11EdgeS005G003082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082E2LogP6 := by
  have hBridge1 : q11EdgeS005G003082E2LogP6 = N3.frac (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401) (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481) := by simp only [q11EdgeS005G003082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082E2LogP5 = N3.frac (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249) (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401) := by simp only [q11EdgeS005G003082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge10 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge9.trans hBridge8
  have hInt11 : (917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (275581812550642479896390654966921442336494922515894279021513914525984486502465473955811942847025267516952490444249 : Int) * (48758474612746880233849 : Int) * (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 : Int) = (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401 : Int) * 917749221453312480674064459105590756852617561083968127781750580806328275729512035319368981420462610333407402015459850749401 * 3913314976239879673033081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082E2LogP5 * (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401) (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401 : Int) * 3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 = (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401 : Int) * 3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082E2LogP5 * (q11EdgeS005G003082E2LogY ^ 2)) = q11EdgeS005G003082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2LogY ^ 2) 5 q11EdgeS005G003082E2LogP5 q11EdgeS005G003082E2LogP6 q11EdgeS005G003082E2LogP5_exact hBridge19
def q11EdgeS005G003082E2LogPositive : QI := ⟨((515635257387 : Rat) / 1099511627776), ((515635257391 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082E2LogPositive_exact : logPos q11EdgeS005G003082E2LogArgument q11EdgeS005G003082E2LogK = q11EdgeS005G003082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082E2LogArgument q11EdgeS005G003082E2LogK q11EdgeS005G003082E2LogDown q11EdgeS005G003082E2LogUp q11EdgeS005G003082E2LogY q11EdgeS005G003082E2LogH0 q11EdgeS005G003082E2LogP6 q11EdgeS005G003082E2LogPositive
    q11EdgeS005G003082E2LogDown_exact q11EdgeS005G003082E2LogUp_exact q11EdgeS005G003082E2LogY_exact q11EdgeS005G003082E2LogH0_exact q11EdgeS005G003082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E2LogDown = N3.frac (878698415733) (1099511627776) := by simp only [q11EdgeS005G003082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082E2LogUp = N3.frac (439349207867) (549755813888) := by simp only [q11EdgeS005G003082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082E2LogY = N3.frac (-220813212043) (1978210043509) := by simp only [q11EdgeS005G003082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082E2LogH0 = N3.frac (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164) (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495) := by simp only [q11EdgeS005G003082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082E2LogP6 = N3.frac (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401) (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481) := by simp only [q11EdgeS005G003082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (878698415733 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1978210043509 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-220813212043 : Int) * 1 < (0 : Int) * 1978210043509 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082E2LogY) = N3.frac (220813212043) (1978210043509) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-220813212043) (1978210043509))
  have hInt18 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-220813212043 : Int) * (456186841562089957459144032604274802943610513854454932152155789337235894558571756480656911776205674868067142637612552470534164 : Int) * (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) = (-100732081777076215126666820780725837570629508967747946173501154650493108020672695146994254087972847446622426016800266855954523864807737052 : Int) * 1978210043509 * 454285864619389677933661907257267424642045692736564223251966537499132496486108457483087645803128992115036663997652626120953495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0) = N3.frac (-100732081777076215126666820780725837570629508967747946173501154650493108020672695146994254087972847446622426016800266855954523864807737052) (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-100732081777076215126666820780725837570629508967747946173501154650493108020672695146994254087972847446622426016800266855954523864807737052 : Int) * (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) = (-201464163554152430253333641561451675141259017935495892347002309300986216041345390293988508175945694893244852033600533711909047729615474104 : Int) * 1 * 898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) = N3.frac (-201464163554152430253333641561451675141259017935495892347002309300986216041345390293988508175945694893244852033600533711909047729615474104) (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7104626185523385665317068845568374907194103727434909084413827002821186297178756890169423788583838788592456807584537680742388325372443504385110021687351785333829 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (220813212043 : Int) * (13436948810985270928919239279178900379635162200770032066822202657754902166819494178546911422456241948914089539573160727541211631017184401 : Int) * (7104626185523385665317068845568374907194103727434909084413827002821186297178756890169423788583838788592456807584537680742388325372443504385110021687351785333829 : Int) = (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * 1978210043509 * 3591441772745737598598112267233058306322872636187787725529327448939029891311086967063830907033944755335659231166226129648043256537844544148513934481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) = N3.frac (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243) (7104626185523385665317068845568374907194103727434909084413827002821186297178756890169423788583838788592456807584537680742388325372443504385110021687351785333829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1978210043509 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-220813212043 : Int) * (-220813212043 : Int) * (3913314976239879673033081 : Int) = (48758474612746880233849 : Int) * 1978210043509 * 1978210043509 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) = N3.frac (48758474612746880233849) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082E2LogY ^ 2) = (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogY) := pow_two q11EdgeS005G003082E2LogY
  have hBridge39 : (q11EdgeS005G003082E2LogY ^ 2) = N3.frac (48758474612746880233849) (3913314976239879673033081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3913314976239879673033081 - (48758474612746880233849 : Int) * 1) * (3913314976239879673033081 : Int) = (3864556501627132792799232 : Int) * 1 * 3913314976239879673033081 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2)) = N3.frac (3864556501627132792799232) (3913314976239879673033081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7104626185523385665317068845568374907194103727434909084413827002821186297178756890169423788583838788592456807584537680742388325372443504385110021687351785333829 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3913314976239879673033081 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7016105139401831582888587170213049350420140984856448419255307313660370925956360863451005229047910130403852155160908188498561044091184457218087107298499166732288 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3864556501627132792799232 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * 3913314976239879673033081 * (7016105139401831582888587170213049350420140984856448419255307313660370925956360863451005229047910130403852155160908188498561044091184457218087107298499166732288 : Int) = (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * 7104626185523385665317068845568374907194103727434909084413827002821186297178756890169423788583838788592456807584537680742388325372443504385110021687351785333829 * (3864556501627132792799232 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))) = N3.frac (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243) (7016105139401831582888587170213049350420140984856448419255307313660370925956360863451005229047910130403852155160908188498561044091184457218087107298499166732288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7016105139401831582888587170213049350420140984856448419255307313660370925956360863451005229047910130403852155160908188498561044091184457218087107298499166732288 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * (3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 : Int) = (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * 1 * 7016105139401831582888587170213049350420140984856448419255307313660370925956360863451005229047910130403852155160908188498561044091184457218087107298499166732288 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2)))) = N3.frac (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243) (3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G003082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G003082E2LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((439349207867 : Int) * 1099511627776 - (878698415733 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082E2LogUp - q11EdgeS005G003082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (878698415733 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (878698415733 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (878698415733 : Int) = (1 : Int) * 1099511627776 * (878698415733 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082E2LogUp - q11EdgeS005G003082E2LogDown) / q11EdgeS005G003082E2LogDown) = N3.frac (1) (878698415733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-201464163554152430253333641561451675141259017935495892347002309300986216041345390293988508175945694893244852033600533711909047729615474104 : Int) * 3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 - (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * 898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955) * (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) = (-129761607185168201447981230274364347721470540309794751619214237146372150063911149398427552459480301394567773562132193708770926272968482021323963593507824909819783 : Int) * 898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 * 3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) = N3.frac (-129761607185168201447981230274364347721470540309794751619214237146372150063911149398427552459480301394567773562132193708770926272968482021323963593507824909819783) (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-129761607185168201447981230274364347721470540309794751619214237146372150063911149398427552459480301394567773562132193708770926272968482021323963593507824909819783 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760) * (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 : Int) = (25887666342318995620457021096150966720809568329162215738396210903555255150677441070258088487469274444859411718524173490753667394459898874591402490269724925995945315941437087017 : Int) * 578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogK : Rat) * L2.lo)) = N3.frac (25887666342318995620457021096150966720809568329162215738396210903555255150677441070258088487469274444859411718524173490753667394459898874591402490269724925995945315941437087017) (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-201464163554152430253333641561451675141259017935495892347002309300986216041345390293988508175945694893244852033600533711909047729615474104 : Int) * 3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 + (2967055827011027357377247563775585004459952270017331628651120580647151370484633126953483253549568905354478427092056579442277713900935414914844941243 : Int) * 898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955) * (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) = (-129761607184189073025067591246429856025424597258322967370108517708917280272297589446167623527585651920896415823365215827830547601752530375736654906585926079209593 : Int) * 898672860014246538510174818771094914957589588579164757354445513615970975923540401291711688435868184740225997019926615392599523240515613955 * 3508052569700915791444293585106524675210070492428224209627653656830185462978180431725502614523955065201926077580454094249280522045592228609043553649249583366144 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) = N3.frac (-129761607184189073025067591246429856025424597258322967370108517708917280272297589446167623527585651920896415823365215827830547601752530375736654906585926079209593) (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (878698415733 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-129761607184189073025067591246429856025424597258322967370108517708917280272297589446167623527585651920896415823365215827830547601752530375736654906585926079209593 : Int) * 878698415733 + (1 : Int) * 578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760) * (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) = (-129761607183530338852299339517024858835474375678401090291079165987985761302920391699841981386558218473183477967906885048037552909753608109668480996550455365066873 : Int) * 578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 * 878698415733 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogUp - q11EdgeS005G003082E2LogDown) / q11EdgeS005G003082E2LogDown)) = N3.frac (-129761607183530338852299339517024858835474375678401090291079165987985761302920391699841981386558218473183477967906885048037552909753608109668480996550455365066873) (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-129761607183530338852299339517024858835474375678401090291079165987985761302920391699841981386558218473183477967906885048037552909753608109668480996550455365066873 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760) * (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 : Int) = (25887666342475194369642651840259180144689618327725623436030405543680248070177727225192261277454309644274523596501712672128378542341945463222709508844906149147476743930645897943 : Int) * 578828674000651105588308441542576571409661631250656994588562853376980601391399771234707931396452585758317802800774925551131286137522717720492186352126181255413760 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogUp - q11EdgeS005G003082E2LogDown) / q11EdgeS005G003082E2LogDown)) + ((q11EdgeS005G003082E2LogK : Rat) * L2.hi)) = N3.frac (25887666342475194369642651840259180144689618327725623436030405543680248070177727225192261277454309644274523596501712672128378542341945463222709508844906149147476743930645897943) (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (515635257387 : Int) * 55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 ≤ (25887666342318995620457021096150966720809568329162215738396210903555255150677441070258088487469274444859411718524173490753667394459898874591402490269724925995945315941437087017 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (25887666342318995620457021096150966720809568329162215738396210903555255150677441070258088487469274444859411718524173490753667394459898874591402490269724925995945315941437087017 : Int) * 1099511627776 < ((515635257387 : Int)+1) * 55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogK : Rat) * L2.lo))) = N3.frac (515635257387) 1099511627776 := root129_rdn_cert (515635257387 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((515635257391 : Int)-1) * 55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 < (25887666342475194369642651840259180144689618327725623436030405543680248070177727225192261277454309644274523596501712672128378542341945463222709508844906149147476743930645897943 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (25887666342475194369642651840259180144689618327725623436030405543680248070177727225192261277454309644274523596501712672128378542341945463222709508844906149147476743930645897943 : Int) * 1099511627776 ≤ (515635257391 : Int) * 55201403999390707548933834223039300099340594410958957156044278466890392436161019443007271899838694167930393486096851878274086583854934474992006907665842176000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogUp - q11EdgeS005G003082E2LogDown) / q11EdgeS005G003082E2LogDown)) + ((q11EdgeS005G003082E2LogK : Rat) * L2.hi))) = N3.frac (515635257391) 1099511627776 := root129_rup_cert (515635257391 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082E2LogPositive.lo = N3.frac (515635257387) (1099511627776) := by simp only [q11EdgeS005G003082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082E2LogPositive.hi = N3.frac (515635257391) (1099511627776) := by simp only [q11EdgeS005G003082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (515635257387 : Int) * 1099511627776 = (515635257387 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogK : Rat) * L2.lo))) = q11EdgeS005G003082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (515635257391 : Int) * 1099511627776 = (515635257391 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082E2LogY * q11EdgeS005G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082E2LogY) * q11EdgeS005G003082E2LogP6) / ((1 : Rat) - (q11EdgeS005G003082E2LogY ^ 2))))) + ((q11EdgeS005G003082E2LogUp - q11EdgeS005G003082E2LogDown) / q11EdgeS005G003082E2LogDown)) + ((q11EdgeS005G003082E2LogK : Rat) * L2.hi))) = q11EdgeS005G003082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082E2LogValue : QI := ⟨((515635257387 : Rat) / 1099511627776), ((515635257391 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082E2LogValue_exact : logI q11EdgeS005G003082E2LogArgument = q11EdgeS005G003082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082E2LogArgument q11EdgeS005G003082E2LogK q11EdgeS005G003082E2LogPositive q11EdgeS005G003082E2LogValue q11EdgeS005G003082E2LogK_exact q11EdgeS005G003082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E2LogArgument = N3.frac (107545059935507145816707947730214272308967201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (107545059935507145816707947730214272308967201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082E2LogPositive.lo = N3.frac (515635257387) (1099511627776) := by simp only [q11EdgeS005G003082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082E2LogPositive.hi = N3.frac (515635257391) (1099511627776) := by simp only [q11EdgeS005G003082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082E2LogValue.lo = N3.frac (515635257387) (1099511627776) := by simp only [q11EdgeS005G003082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082E2LogValue.hi = N3.frac (515635257391) (1099511627776) := by simp only [q11EdgeS005G003082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (515635257387 : Int) * 1099511627776 = (515635257387 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082E2LogPositive.lo = q11EdgeS005G003082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (515635257391 : Int) * 1099511627776 = (515635257391 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082E2LogPositive.hi = q11EdgeS005G003082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082E2AtanMagnitude : Rat := ((4854583558489109722351 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082E2AtanReduced : Rat := ((4854583558489109722351 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082E2AtanRatio : Rat := ((545211725928219444702 : Rat) / 23182494340589109722351)
def q11EdgeS005G003082E2AtanDown : Rat := ((25858590687 : Rat) / 1099511627776)
def q11EdgeS005G003082E2AtanUp : Rat := ((808080959 : Rat) / 34359738368)
def q11EdgeS005G003082E2AtanIndex : Nat := 2
theorem q11EdgeS005G003082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082E2AtanArgument = q11EdgeS005G003082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082E2AtanArgument = N3.frac (-4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4854583558489109722351 : Int) * 1 < (0 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G003082E2AtanArgument) = N3.frac (4854583558489109722351) (9163955391050000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4854583558489109722351) (9163955391050000000000))
  have hBridge8 : q11EdgeS005G003082E2AtanMagnitude = N3.frac (4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4854583558489109722351 : Int) * 9163955391050000000000 = (4854583558489109722351 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G003082E2AtanArgument) = q11EdgeS005G003082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G003082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082E2AtanMagnitude = q11EdgeS005G003082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G003082E2AtanMagnitude = N3.frac (4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4854583558489109722351 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082E2AtanReduced = N3.frac (4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4854583558489109722351 : Int) * 9163955391050000000000 = (4854583558489109722351 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082E2AtanMagnitude = q11EdgeS005G003082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082E2AtanIndex_exact : atIdx q11EdgeS005G003082E2AtanReduced = q11EdgeS005G003082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G003082E2AtanReduced = N3.frac (4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9163955391050000000000 ≤ (4854583558489109722351 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9163955391050000000000 ≤ (4854583558489109722351 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4854583558489109722351 : Int) * 8 < (5 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G003082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G003082E2AtanIndex]
theorem q11EdgeS005G003082E2AtanRatio_exact : (q11EdgeS005G003082E2AtanReduced - (q11EdgeS005G003082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082E2AtanReduced * ((q11EdgeS005G003082E2AtanIndex : Rat) / 4)) = q11EdgeS005G003082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G003082E2AtanReduced = N3.frac (4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G003082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4854583558489109722351 : Int) * 2 - (1 : Int) * 9163955391050000000000) * (9163955391050000000000 : Int) = (272605862964109722351 : Int) * 9163955391050000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082E2AtanReduced - ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (272605862964109722351) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4854583558489109722351 : Int) * (1 : Int) * (18327910782100000000000 : Int) = (4854583558489109722351 : Int) * 9163955391050000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082E2AtanReduced * ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (4854583558489109722351) (18327910782100000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18327910782100000000000 + (4854583558489109722351 : Int) * 1) * (18327910782100000000000 : Int) = (23182494340589109722351 : Int) * 1 * 18327910782100000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082E2AtanReduced * ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23182494340589109722351) (18327910782100000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23182494340589109722351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23182494340589109722351 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (272605862964109722351 : Int) * 18327910782100000000000 * (23182494340589109722351 : Int) = (545211725928219444702 : Int) * 9163955391050000000000 * (23182494340589109722351 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082E2AtanReduced - ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082E2AtanReduced * ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (545211725928219444702) (23182494340589109722351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082E2AtanRatio = N3.frac (545211725928219444702) (23182494340589109722351) := by simp only [q11EdgeS005G003082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (23182494340589109722351 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (23182494340589109722351 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (545211725928219444702 : Int) * 23182494340589109722351 = (545211725928219444702 : Int) * 23182494340589109722351 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082E2AtanReduced - ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082E2AtanReduced * ((q11EdgeS005G003082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082E2AtanDown_exact : rdn q11EdgeS005G003082E2AtanRatio = q11EdgeS005G003082E2AtanDown := by
  have hBridge1 : q11EdgeS005G003082E2AtanRatio = N3.frac (545211725928219444702) (23182494340589109722351) := by simp only [q11EdgeS005G003082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23182494340589109722351 : Nat) := by decide +kernel
  have hInt3 : (25858590687 : Int) * 23182494340589109722351 ≤ (545211725928219444702 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (545211725928219444702 : Int) * 1099511627776 < ((25858590687 : Int)+1) * 23182494340589109722351 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082E2AtanRatio) = N3.frac (25858590687) 1099511627776 := root129_rdn_cert (25858590687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25858590687 : Int) * 1099511627776 = (25858590687 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082E2AtanRatio) = q11EdgeS005G003082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082E2AtanUp_exact : rup q11EdgeS005G003082E2AtanRatio = q11EdgeS005G003082E2AtanUp := by
  have hBridge1 : q11EdgeS005G003082E2AtanRatio = N3.frac (545211725928219444702) (23182494340589109722351) := by simp only [q11EdgeS005G003082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23182494340589109722351 : Nat) := by decide +kernel
  have hInt3 : ((25858590688 : Int)-1) * 23182494340589109722351 < (545211725928219444702 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (545211725928219444702 : Int) * 1099511627776 ≤ (25858590688 : Int) * 23182494340589109722351 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082E2AtanRatio) = N3.frac (25858590688) 1099511627776 := root129_rup_cert (25858590688 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082E2AtanUp = N3.frac (808080959) (34359738368) := by simp only [q11EdgeS005G003082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25858590688 : Int) * 34359738368 = (808080959 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082E2AtanRatio) = q11EdgeS005G003082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082E2AtanH0 : Rat := ((993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G003082E2AtanH1 : Rat := ((822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G003082E2AtanH2 : Rat := ((135993497937885838675062660788560982932033469412526180310833723356109062557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G003082E2AtanH3 : Rat := ((16069605099235102554660183368919728795196243889031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G003082E2AtanH4 : Rat := ((13292166015350060693580215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082E2AtanP1 : Rat := ((668666712317803131969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082E2AtanP2 : Rat := ((447115172161899694735025462545305629816961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082E2AtanP3 : Rat := ((298971032196906002616183550996064778084657505416390317997526209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082E2AtanP4 : Rat := ((199911977177365203742608319375942200413207007862211013092051698832036505614363275521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082E2AtanP5 : Rat := ((133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082E2AtanP6 : Rat := ((89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082E2AtanH6_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 6 0 = q11EdgeS005G003082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082E2AtanH5_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 5 1 = q11EdgeS005G003082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-668666712317803131969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH6)) = q11EdgeS005G003082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E2AtanDown ^ 2) 5 0 q11EdgeS005G003082E2AtanH6 q11EdgeS005G003082E2AtanH5 q11EdgeS005G003082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_51e599449ca7d3e3 : q11EdgeS005G003082E2AtanH4 = N3.frac (13292166015350060693580215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanH4_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 4 2 = q11EdgeS005G003082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH4 = N3.frac (13292166015350060693580215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51e599449ca7d3e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-668666712317803131969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-668666712317803131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH5) = N3.frac (-668666712317803131969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-668666712317803131969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292166015350060693580215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH5)) = N3.frac (13292166015350060693580215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292166015350060693580215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292166015350060693580215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH5)) = q11EdgeS005G003082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E2AtanDown ^ 2) 4 1 q11EdgeS005G003082E2AtanH5 q11EdgeS005G003082E2AtanH4 q11EdgeS005G003082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4f31c6c5ea08a92 : q11EdgeS005G003082E2AtanH3 = N3.frac (16069605099235102554660183368919728795196243889031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanH3_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 3 3 = q11EdgeS005G003082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH3 = N3.frac (16069605099235102554660183368919728795196243889031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4f31c6c5ea08a92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E2AtanH4 = N3.frac (13292166015350060693580215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51e599449ca7d3e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-668666712317803131969 : Int) * (13292166015350060693580215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-987558772118506511478541565626345859859154815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH4) = N3.frac (-987558772118506511478541565626345859859154815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-987558772118506511478541565626345859859154815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069605099235102554660183368919728795196243889031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH4)) = N3.frac (16069605099235102554660183368919728795196243889031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069605099235102554660183368919728795196243889031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069605099235102554660183368919728795196243889031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH4)) = q11EdgeS005G003082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E2AtanDown ^ 2) 3 2 q11EdgeS005G003082E2AtanH4 q11EdgeS005G003082E2AtanH3 q11EdgeS005G003082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_658f4f7692d221b3 : q11EdgeS005G003082E2AtanH2 = N3.frac (135993497937885838675062660788560982932033469412526180310833723356109062557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanH2_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 2 4 = q11EdgeS005G003082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH2 = N3.frac (135993497937885838675062660788560982932033469412526180310833723356109062557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_658f4f7692d221b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E2AtanH3 = N3.frac (16069605099235102554660183368919728795196243889031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4f31c6c5ea08a92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-668666712317803131969 : Int) * (16069605099235102554660183368919728795196243889031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10745210009950940570249353728748557336558129379295892905990828684532039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH3) = N3.frac (-10745210009950940570249353728748557336558129379295892905990828684532039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10745210009950940570249353728748557336558129379295892905990828684532039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135993497937885838675062660788560982932033469412526180310833723356109062557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH3)) = N3.frac (135993497937885838675062660788560982932033469412526180310833723356109062557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135993497937885838675062660788560982932033469412526180310833723356109062557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135993497937885838675062660788560982932033469412526180310833723356109062557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH3)) = q11EdgeS005G003082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E2AtanDown ^ 2) 2 3 q11EdgeS005G003082E2AtanH3 q11EdgeS005G003082E2AtanH2 q11EdgeS005G003082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a6fd84e2d70bb162 : q11EdgeS005G003082E2AtanH1 = N3.frac (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanH1_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 1 5 = q11EdgeS005G003082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH1 = N3.frac (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6fd84e2d70bb162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E2AtanH2 = N3.frac (135993497937885838675062660788560982932033469412526180310833723356109062557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_658f4f7692d221b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-668666712317803131969 : Int) * (135993497937885838675062660788560982932033469412526180310833723356109062557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-90934325162724063550296448336765582564582267130379841839598306358238431197548668574159147584733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH2) = N3.frac (-90934325162724063550296448336765582564582267130379841839598306358238431197548668574159147584733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-90934325162724063550296448336765582564582267130379841839598306358238431197548668574159147584733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH2)) = N3.frac (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH2)) = q11EdgeS005G003082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E2AtanDown ^ 2) 1 4 q11EdgeS005G003082E2AtanH2 q11EdgeS005G003082E2AtanH1 q11EdgeS005G003082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec2a27525e78c248 : q11EdgeS005G003082E2AtanH0 = N3.frac (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanH0_exact : hsum (-q11EdgeS005G003082E2AtanDown ^ 2) 0 6 = q11EdgeS005G003082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge8 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (-668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082E2AtanH0 = N3.frac (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec2a27525e78c248
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082E2AtanH1 = N3.frac (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6fd84e2d70bb162
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-668666712317803131969 : Int) * (822082205854062209531432467530267267374347494305920176904092224092479879131953965753117926027827561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-183233001947801076415747721814654712096187549346063043894362170955772250551576725567915834229452572811830231444952799203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH1) = N3.frac (-183233001947801076415747721814654712096187549346063043894362170955772250551576725567915834229452572811830231444952799203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-183233001947801076415747721814654712096187549346063043894362170955772250551576725567915834229452572811830231444952799203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH1)) = N3.frac (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082E2AtanDown ^ 2)) * q11EdgeS005G003082E2AtanH1)) = q11EdgeS005G003082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082E2AtanDown ^ 2) 0 5 q11EdgeS005G003082E2AtanH1 q11EdgeS005G003082E2AtanH0 q11EdgeS005G003082E2AtanH1_exact hBridge33
theorem q11EdgeS005G003082E2AtanP0_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9ee7e2911461fde : q11EdgeS005G003082E2AtanP1 = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanP1_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP1 = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9ee7e2911461fde
  have hBridge2 : q11EdgeS005G003082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge10 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (668666712317803131969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E2AtanP0 * (q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (668666712317803131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (668666712317803131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E2AtanP0 * (q11EdgeS005G003082E2AtanDown ^ 2)) = q11EdgeS005G003082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2AtanDown ^ 2) 0 q11EdgeS005G003082E2AtanP0 q11EdgeS005G003082E2AtanP1 q11EdgeS005G003082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc6b69d8941477ca : q11EdgeS005G003082E2AtanP2 = N3.frac (447115172161899694735025462545305629816961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanP2_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP2 = N3.frac (447115172161899694735025462545305629816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc6b69d8941477ca
  have hBridge2 : q11EdgeS005G003082E2AtanP1 = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9ee7e2911461fde
  have hBridge3 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge10 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (668666712317803131969 : Int) * (668666712317803131969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (447115172161899694735025462545305629816961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E2AtanP1 * (q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (447115172161899694735025462545305629816961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (447115172161899694735025462545305629816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (447115172161899694735025462545305629816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E2AtanP1 * (q11EdgeS005G003082E2AtanDown ^ 2)) = q11EdgeS005G003082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2AtanDown ^ 2) 1 q11EdgeS005G003082E2AtanP1 q11EdgeS005G003082E2AtanP2 q11EdgeS005G003082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad873819c9ace049 : q11EdgeS005G003082E2AtanP3 = N3.frac (298971032196906002616183550996064778084657505416390317997526209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanP3_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP3 = N3.frac (298971032196906002616183550996064778084657505416390317997526209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad873819c9ace049
  have hBridge2 : q11EdgeS005G003082E2AtanP2 = N3.frac (447115172161899694735025462545305629816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc6b69d8941477ca
  have hBridge3 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge10 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (447115172161899694735025462545305629816961 : Int) * (668666712317803131969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (298971032196906002616183550996064778084657505416390317997526209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E2AtanP2 * (q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (298971032196906002616183550996064778084657505416390317997526209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298971032196906002616183550996064778084657505416390317997526209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (298971032196906002616183550996064778084657505416390317997526209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E2AtanP2 * (q11EdgeS005G003082E2AtanDown ^ 2)) = q11EdgeS005G003082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2AtanDown ^ 2) 2 q11EdgeS005G003082E2AtanP2 q11EdgeS005G003082E2AtanP3 q11EdgeS005G003082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1dcfc6a5946e16b6 : q11EdgeS005G003082E2AtanP4 = N3.frac (199911977177365203742608319375942200413207007862211013092051698832036505614363275521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanP4_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP4 = N3.frac (199911977177365203742608319375942200413207007862211013092051698832036505614363275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1dcfc6a5946e16b6
  have hBridge2 : q11EdgeS005G003082E2AtanP3 = N3.frac (298971032196906002616183550996064778084657505416390317997526209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad873819c9ace049
  have hBridge3 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge10 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298971032196906002616183550996064778084657505416390317997526209 : Int) * (668666712317803131969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (199911977177365203742608319375942200413207007862211013092051698832036505614363275521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E2AtanP3 * (q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (199911977177365203742608319375942200413207007862211013092051698832036505614363275521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199911977177365203742608319375942200413207007862211013092051698832036505614363275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (199911977177365203742608319375942200413207007862211013092051698832036505614363275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E2AtanP3 * (q11EdgeS005G003082E2AtanDown ^ 2)) = q11EdgeS005G003082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2AtanDown ^ 2) 3 q11EdgeS005G003082E2AtanP3 q11EdgeS005G003082E2AtanP4 q11EdgeS005G003082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98cc731f795e7a44 : q11EdgeS005G003082E2AtanP5 = N3.frac (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanP5_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP5 = N3.frac (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98cc731f795e7a44
  have hBridge2 : q11EdgeS005G003082E2AtanP4 = N3.frac (199911977177365203742608319375942200413207007862211013092051698832036505614363275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1dcfc6a5946e16b6
  have hBridge3 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge10 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199911977177365203742608319375942200413207007862211013092051698832036505614363275521 : Int) * (668666712317803131969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E2AtanP4 * (q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E2AtanP4 * (q11EdgeS005G003082E2AtanDown ^ 2)) = q11EdgeS005G003082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2AtanDown ^ 2) 4 q11EdgeS005G003082E2AtanP4 q11EdgeS005G003082E2AtanP5 q11EdgeS005G003082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4eefe41c04b701a8 : q11EdgeS005G003082E2AtanP6 = N3.frac (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanP6_exact : (q11EdgeS005G003082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G003082E2AtanP6 = N3.frac (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4eefe41c04b701a8
  have hBridge2 : q11EdgeS005G003082E2AtanP5 = N3.frac (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98cc731f795e7a44
  have hBridge3 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25858590687 : Int) * (25858590687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668666712317803131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082E2AtanDown ^ 2) = (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanDown) := pow_two q11EdgeS005G003082E2AtanDown
  have hBridge10 : (q11EdgeS005G003082E2AtanDown ^ 2) = N3.frac (668666712317803131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133674484532140484074861909185677887483254030164217460224601029953850583262014172174964258424307470230849 : Int) * (668666712317803131969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082E2AtanP5 * (q11EdgeS005G003082E2AtanDown ^ 2)) = N3.frac (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082E2AtanP5 * (q11EdgeS005G003082E2AtanDown ^ 2)) = q11EdgeS005G003082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082E2AtanDown ^ 2) 5 q11EdgeS005G003082E2AtanP5 q11EdgeS005G003082E2AtanP6 q11EdgeS005G003082E2AtanP5_exact hBridge19
def q11EdgeS005G003082E2AtanSeries : QI := ⟨((403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697 : Rat) / (5005 * 2 ^ 520)), ((403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G003082E2AtanShifted : QI := ⟨((798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Rat) / (477313995361328125 * 2 ^ 520)), ((159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G003082E2AtanPositive : QI := ⟨((798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Rat) / (477313995361328125 * 2 ^ 520)), ((159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G003082E2AtanValue : QI := ⟨((-535639762025 : Rat) / 1099511627776), ((-535639762023 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8a27422655195fbd : q11EdgeS005G003082E2AtanSeries.lo = N3.frac (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e949956f28e73060 : q11EdgeS005G003082E2AtanSeries.hi = N3.frac (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanSeries_exact : atser q11EdgeS005G003082E2AtanRatio = q11EdgeS005G003082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082E2AtanRatio q11EdgeS005G003082E2AtanDown q11EdgeS005G003082E2AtanUp q11EdgeS005G003082E2AtanH0 q11EdgeS005G003082E2AtanP6 q11EdgeS005G003082E2AtanSeries
    q11EdgeS005G003082E2AtanDown_exact q11EdgeS005G003082E2AtanUp_exact q11EdgeS005G003082E2AtanH0_exact q11EdgeS005G003082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E2AtanDown = N3.frac (25858590687) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082E2AtanUp = N3.frac (808080959) (34359738368) := by simp only [q11EdgeS005G003082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082E2AtanH0 = N3.frac (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec2a27525e78c248
  have hBridge7 : q11EdgeS005G003082E2AtanP6 = N3.frac (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4eefe41c04b701a8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25858590687 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25858590687 : Int) * (993982970061512005941113133499344916904840542689904989395909490097193562225932283206845545178623612530010890978062832150557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (25702998772669214173967556744319548188876298522421203087707898896522208173011847528425182709203394298446836133453907872749237422062659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanH0) = N3.frac (25702998772669214173967556744319548188876298522421203087707898896522208173011847528425182709203394298446836133453907872749237422062659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25858590687 : Int) * (89383678092883405657082166151720712714920710411221823007204660464427670751890149897760751862568430974178088757695043641911681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) = N3.frac (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) / (13 : Rat)) = N3.frac (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((25702998772669214173967556744319548188876298522421203087707898896522208173011847528425182709203394298446836133453907872749237422062659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanH0) - ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) / (13 : Rat))) = N3.frac (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((25702998772669214173967556744319548188876298522421203087707898896522208173011847528425182709203394298446836133453907872749237422062659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2311335945902440754501068017244671850835051168183044572705264766988446461689928917793270180267529933089083863429192455104795957183114847 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (403949245151438187298995584229815670795771671447589131078549257031260582662932669456751810744210640525806743813698623504155840016236172980205469964805920881887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanH0) + ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) / (13 : Rat))) = N3.frac (403949245151438187298995584229815670795771671447589131078549257031260582662932669456751810744210640525806743813698623504155840016236172980205469964805920881887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((808080959 : Int) * 1099511627776 - (25858590687 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082E2AtanUp - q11EdgeS005G003082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((403949245151438187298995584229815670795771671447589131078549257031260582662932669456751810744210640525806743813698623504155840016236172980205469964805920881887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanH0) + ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G003082E2AtanUp - q11EdgeS005G003082E2AtanDown)) = N3.frac (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082E2AtanSeries.lo = N3.frac (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a27422655195fbd
  have hBridge52 : q11EdgeS005G003082E2AtanSeries.hi = N3.frac (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e949956f28e73060
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanH0) - ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) / (13 : Rat))) = q11EdgeS005G003082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanH0) + ((q11EdgeS005G003082E2AtanDown * q11EdgeS005G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G003082E2AtanUp - q11EdgeS005G003082E2AtanDown)) = q11EdgeS005G003082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ca0fb57f808a8461 : q11EdgeS005G003082E2AtanShifted.lo = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc59d70a12e8ff2f : q11EdgeS005G003082E2AtanShifted.hi = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanShifted_exact : atanS q11EdgeS005G003082E2AtanReduced = q11EdgeS005G003082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082E2AtanReduced q11EdgeS005G003082E2AtanRatio q11EdgeS005G003082E2AtanIndex q11EdgeS005G003082E2AtanSeries q11EdgeS005G003082E2AtanShifted
    q11EdgeS005G003082E2AtanIndex_exact q11EdgeS005G003082E2AtanRatio_exact q11EdgeS005G003082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082E2AtanSeries.lo = N3.frac (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a27422655195fbd
  have hBridge9 : q11EdgeS005G003082E2AtanSeries.hi = N3.frac (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e949956f28e73060
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (403949245151438187297215855551470791414805849074310733753406267631759638341949615586170706968709395259105925774892625455677245441395694789774777077774922449697 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G003082E2AtanSeries.lo) = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (403949245167062538793327125347880564930886468807860864782587437641310663245857655009544737672912772571639521129353557294418480163827890098480307832763903212767 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G003082E2AtanSeries.hi) = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082E2AtanShifted.lo = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca0fb57f808a8461
  have hBridge21 : q11EdgeS005G003082E2AtanShifted.hi = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc59d70a12e8ff2f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G003082E2AtanSeries.lo) = q11EdgeS005G003082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G003082E2AtanSeries.hi) = q11EdgeS005G003082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8ab865c6517e8b3a : q11EdgeS005G003082E2AtanPositive.lo = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4023966182468b1e : q11EdgeS005G003082E2AtanPositive.hi = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082E2AtanPositive_exact : atanP q11EdgeS005G003082E2AtanMagnitude = q11EdgeS005G003082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082E2AtanMagnitude q11EdgeS005G003082E2AtanReduced q11EdgeS005G003082E2AtanShifted q11EdgeS005G003082E2AtanPositive
    q11EdgeS005G003082E2AtanReduced_exact q11EdgeS005G003082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E2AtanMagnitude = N3.frac (4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4854583558489109722351 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082E2AtanShifted.lo = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca0fb57f808a8461
  have hBridge10 : q11EdgeS005G003082E2AtanShifted.hi = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc59d70a12e8ff2f
  have hBridge11 : q11EdgeS005G003082E2AtanPositive.lo = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ab865c6517e8b3a
  have hBridge12 : q11EdgeS005G003082E2AtanPositive.hi = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4023966182468b1e
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082E2AtanShifted.lo = q11EdgeS005G003082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082E2AtanShifted.hi = q11EdgeS005G003082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082E2AtanValue_exact : atanI q11EdgeS005G003082E2AtanArgument = q11EdgeS005G003082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082E2AtanArgument q11EdgeS005G003082E2AtanMagnitude q11EdgeS005G003082E2AtanPositive q11EdgeS005G003082E2AtanValue
    q11EdgeS005G003082E2AtanMagnitude_exact q11EdgeS005G003082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E2AtanArgument = N3.frac (-4854583558489109722351) (9163955391050000000000) := by simp only [q11EdgeS005G003082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4854583558489109722351 : Int) * 1 < (0 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082E2AtanPositive.lo = N3.frac (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ab865c6517e8b3a
  have hBridge10 : q11EdgeS005G003082E2AtanPositive.hi = N3.frac (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4023966182468b1e
  have hBridge11 : (-q11EdgeS005G003082E2AtanPositive.hi) = N3.frac (-159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-535639762025 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (-159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281824745937011824189343773793801138611793345503713853021671638830315820386789358355209511650707550360699234521649997790783459905756184055404988341377950434885380415177097216 rfl
  have hInt14 : (-159626463245492198368747521998633927679731759717268278073078386978673171818125891209142987274172104066040567808679448394762585133569823688447188696246946590908088810069889059 : Int) * 1099511627776 < ((-535639762025 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45841653913391976998976514858641536525092523305196932405605827116107172633318564588605824591115455770104522559518765317239187474486943789233197270318587165114619584822902783 rfl
  have hBridge15 : (rdn (-q11EdgeS005G003082E2AtanPositive.hi)) = N3.frac (-535639762025) 1099511627776 := root129_rdn_cert (-535639762025 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G003082E2AtanPositive.lo) = N3.frac (-798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-535639762023 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1409123731673042282144230724823907127624710739170909516533555833277034302747571706326910677206889340105397892779227400062371991837018932476786480505574905652845313683481427967 rfl
  have hInt19 : (-798132316225970937568864789526089844055871740091463449466935558641366991417621711806862830989785995299783460681197818959880514594003314594356206721099247146720031747779243857 : Int) * 1099511627776 ≤ (-535639762023 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 229208267578976723797370718438306248059718604873644410602831496455080662352967908392166004002225690548620892626616415477741245064196706746404447552907782347154686316518572032 rfl
  have hBridge20 : (rup (-q11EdgeS005G003082E2AtanPositive.lo)) = N3.frac (-535639762023) 1099511627776 := root129_rup_cert (-535639762023 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G003082E2AtanValue.lo = N3.frac (-535639762025) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G003082E2AtanValue.hi = N3.frac (-535639762023) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-535639762025 : Int) * 1099511627776 = (-535639762025 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G003082E2AtanPositive.hi)) = q11EdgeS005G003082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-535639762023 : Int) * 1099511627776 = (-535639762023 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G003082E2AtanPositive.lo)) = q11EdgeS005G003082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G003082E2 : EV := ⟨⟨((-50135845475 : Rat) / 549755813888), ((-100271690945 : Rat) / 1099511627776)⟩, ⟨((515635257387 : Rat) / 2199023255552), ((515635257391 : Rat) / 2199023255552)⟩, ⟨((-535639762025 : Rat) / 1099511627776), ((-535639762023 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082E2AtU_exact : edge q11EdgeS005G003082E2U q11EdgeS005G003082Y = q11EdgeS005G003082E2 := by
  refine q11Edge082_exact q11EdgeS005G003082E2U q11EdgeS005G003082Y q11EdgeS005G003082E2LogArgument q11EdgeS005G003082E2AtanArgument q11EdgeS005G003082E2LogValue q11EdgeS005G003082E2AtanValue q11EdgeS005G003082E2
    q11EdgeS005G003082E2LogArgument_exact q11EdgeS005G003082E2AtanArgument_exact q11EdgeS005G003082E2LogValue_exact q11EdgeS005G003082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082E2U = N3.frac (-4854583558489109722351) (8202764188675058005000) := by simp only [q11EdgeS005G003082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (8202764188675058005000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4854583558489109722351 : Int) * 1 < (0 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G003082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082E2LogValue.lo = N3.frac (515635257387) (1099511627776) := by simp only [q11EdgeS005G003082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082E2LogValue.hi = N3.frac (515635257391) (1099511627776) := by simp only [q11EdgeS005G003082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (515635257387 : Int) * (2199023255552 : Int) = (515635257387 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) = N3.frac (515635257387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (515635257391 : Int) * (2199023255552 : Int) = (515635257391 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) = N3.frac (515635257391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082E2AtanValue.lo = N3.frac (-535639762025) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082E2AtanValue.hi = N3.frac (-535639762023) (1099511627776) := by simp only [q11EdgeS005G003082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((515635257391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1683387998161 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1683387998161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4854583558489109722351 : Int) * (-1683387998161 : Int) * (18038069210705586023617538293760000 : Int) = (8172147698430286273227532408596511 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) - (1 : Rat))) = N3.frac (8172147698430286273227532408596511) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (-535639762025 : Int) * (14092241570863739080951201792 : Int) = (-7669654507608965335744140625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.lo) = N3.frac (-7669654507608965335744140625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8172147698430286273227532408596511 : Int) * 14092241570863739080951201792 + (-7669654507608965335744140625 : Int) * 18038069210705586023617538293760000) * (18038069210705586023617538293760000 : Int) = (-1645010071309189356524967591403489 : Int) * 18038069210705586023617538293760000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.lo)) = N3.frac (-1645010071309189356524967591403489) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((515635257387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1683387998165 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1683387998165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4854583558489109722351 : Int) * (-1683387998165 : Int) * (3607613842141117204723507658752000 : Int) = (1634429539689940921492297769497183 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) - (1 : Rat))) = N3.frac (1634429539689940921492297769497183) (3607613842141117204723507658752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (-535639762023 : Int) * (14092241570863739080951201792 : Int) = (-7669654507580327975147109375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.hi) = N3.frac (-7669654507580327975147109375) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3607613842141117204723507658752000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1634429539689940921492297769497183 : Int) * 14092241570863739080951201792 + (-7669654507580327975147109375 : Int) * 3607613842141117204723507658752000) * (3607613842141117204723507658752000 : Int) = (-329002014250623040145362230502817 : Int) * 3607613842141117204723507658752000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.hi)) = N3.frac (-329002014250623040145362230502817) (3607613842141117204723507658752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18038069210705586023617538293760000 : Nat) := by decide +kernel
  have hInt79 : (-100271690950 : Int) * 18038069210705586023617538293760000 ≤ (-1645010071309189356524967591403489 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1645010071309189356524967591403489 : Int) * 1099511627776 < ((-100271690950 : Int)+1) * 18038069210705586023617538293760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.lo))) = N3.frac (-100271690950) 1099511627776 := root129_rdn_cert (-100271690950 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3607613842141117204723507658752000 : Nat) := by decide +kernel
  have hInt83 : ((-100271690945 : Int)-1) * 3607613842141117204723507658752000 < (-329002014250623040145362230502817 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-329002014250623040145362230502817 : Int) * 1099511627776 ≤ (-100271690945 : Int) * 3607613842141117204723507658752000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.hi))) = N3.frac (-100271690945) 1099511627776 := root129_rup_cert (-100271690945 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082E2.g.lo = N3.frac (-50135845475) (549755813888) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-100271690950 : Int) * 549755813888 = (-50135845475 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.lo))) = q11EdgeS005G003082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082E2.g.hi = N3.frac (-100271690945) (1099511627776) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-100271690945 : Int) * 1099511627776 = (-100271690945 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082E2AtanValue.hi))) = q11EdgeS005G003082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082E2.l.lo = N3.frac (515635257387) (2199023255552) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (515635257387 : Int) * 2199023255552 = (515635257387 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.lo) = q11EdgeS005G003082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082E2.l.hi = N3.frac (515635257391) (2199023255552) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (515635257391 : Int) * 2199023255552 = (515635257391 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082E2LogValue.hi) = q11EdgeS005G003082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082E2.a.lo = N3.frac (-535639762025) (1099511627776) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-535639762025 : Int) * 1099511627776 = (-535639762025 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082E2AtanValue.lo = q11EdgeS005G003082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082E2.a.hi = N3.frac (-535639762023) (1099511627776) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-535639762023 : Int) * 1099511627776 = (-535639762023 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082E2AtanValue.hi = q11EdgeS005G003082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082E2_exact : edge (q11EdgeS005G003082X - 2) q11EdgeS005G003082Y = q11EdgeS005G003082E2 := by
  rw [q11EdgeS005G003082E2U_exact]
  exact q11EdgeS005G003082E2AtU_exact

end Li2Lean.P0.Q11Data
end
