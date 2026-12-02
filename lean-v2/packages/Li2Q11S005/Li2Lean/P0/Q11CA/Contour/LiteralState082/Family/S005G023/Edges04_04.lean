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

def q11EdgeS005G023082P04U : Rat := ((-16212734698159836340909 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082P04LogArgument : Rat := ((976321096934017884455461449976839178066946281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082P04AtanArgument : Rat := ((-16212734698159836340909 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082P04U_exact : q11EdgeS005G023082X - pinnedEdge 4 = q11EdgeS005G023082P04U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (24 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (-16212734698159836340909 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 4) = N3.frac (-16212734698159836340909) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P04U = N3.frac (-16212734698159836340909) (32210325147922502045000) := by simp only [q11EdgeS005G023082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-16212734698159836340909 : Int) * 32210325147922502045000 = (-16212734698159836340909 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 4) = q11EdgeS005G023082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P04LogArgument_exact : q11EdgeS005G023082P04U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P04LogArgument := by
  have hBridge1 : q11EdgeS005G023082P04U = N3.frac (-16212734698159836340909) (32210325147922502045000) := by simp only [q11EdgeS005G023082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16212734698159836340909 : Int) * (-16212734698159836340909 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (262852766392915919584538949976839178066946281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04U * q11EdgeS005G023082P04U) = N3.frac (262852766392915919584538949976839178066946281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04U ^ 2) = (q11EdgeS005G023082P04U * q11EdgeS005G023082P04U) := pow_two q11EdgeS005G023082P04U
  have hBridge8 : (q11EdgeS005G023082P04U ^ 2) = N3.frac (262852766392915919584538949976839178066946281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((262852766392915919584538949976839178066946281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (976321096934017884455461449976839178066946281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P04U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P04LogArgument = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (976321096934017884455461449976839178066946281 : Int) * 1037505046134888753246295861253029182025000000 = (976321096934017884455461449976839178066946281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P04U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P04AtanArgument_exact : q11EdgeS005G023082P04U / q11EdgeS005G023082Y = q11EdgeS005G023082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P04U = N3.frac (-16212734698159836340909) (32210325147922502045000) := by simp only [q11EdgeS005G023082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16212734698159836340909 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (-16212734698159836340909 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04U / q11EdgeS005G023082Y) = N3.frac (-16212734698159836340909) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P04AtanArgument = N3.frac (-16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-16212734698159836340909 : Int) * 26710827964350000000000 = (-16212734698159836340909 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P04U / q11EdgeS005G023082Y) = q11EdgeS005G023082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P04LogK : Int := 0
def q11EdgeS005G023082P04LogDown : Rat := ((129333876799 : Rat) / 137438953472)
def q11EdgeS005G023082P04LogUp : Rat := ((1034671014393 : Rat) / 1099511627776)
def q11EdgeS005G023082P04LogY : Rat := ((-8105076673 : Rat) / 266772830271)
theorem q11EdgeS005G023082P04LogK_exact : logRed q11EdgeS005G023082P04LogArgument = q11EdgeS005G023082P04LogK := by
  have hBridge1 : q11EdgeS005G023082P04LogArgument = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-139711943418065173819474387320948696910499879 : Int) * 976321096934017884455461449976839178066946281 + (131472823540344135612266532896950137187164750 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P04LogArgument.num = (976321096934017884455461449976839178066946281 : Int) ∧ q11EdgeS005G023082P04LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-139711943418065173819474387320948696910499879) (131472823540344135612266532896950137187164750) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 976321096934017884455461449976839178066946281 := by decide +kernel
  have hInt6 : (976321096934017884455461449976839178066946281 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 976321096934017884455461449976839178066946281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (976321096934017884455461449976839178066946281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (976321096934017884455461449976839178066946281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P04LogArgument / pow2z (0 : Int)) = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (976321096934017884455461449976839178066946281 : Int) * 3 ≤ (4 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1037505046134888753246295861253029182025000000 ≤ (976321096934017884455461449976839178066946281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 976321096934017884455461449976839178066946281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082P04LogDown_exact : rdn (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK) = q11EdgeS005G023082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogArgument = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (976321096934017884455461449976839178066946281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (976321096934017884455461449976839178066946281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK) = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : (1034671014392 : Int) * 1037505046134888753246295861253029182025000000 ≤ (976321096934017884455461449976839178066946281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (976321096934017884455461449976839178066946281 : Int) * 1099511627776 < ((1034671014392 : Int)+1) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK)) = N3.frac (1034671014392) 1099511627776 := root129_rdn_cert (1034671014392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P04LogDown = N3.frac (129333876799) (137438953472) := by simp only [q11EdgeS005G023082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1034671014392 : Int) * 137438953472 = (129333876799 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK)) = q11EdgeS005G023082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P04LogUp_exact : rup (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK) = q11EdgeS005G023082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogArgument = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (976321096934017884455461449976839178066946281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (976321096934017884455461449976839178066946281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK) = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : ((1034671014393 : Int)-1) * 1037505046134888753246295861253029182025000000 < (976321096934017884455461449976839178066946281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (976321096934017884455461449976839178066946281 : Int) * 1099511627776 ≤ (1034671014393 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK)) = N3.frac (1034671014393) 1099511627776 := root129_rup_cert (1034671014393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P04LogUp = N3.frac (1034671014393) (1099511627776) := by simp only [q11EdgeS005G023082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1034671014393 : Int) * 1099511627776 = (1034671014393 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P04LogArgument / pow2z q11EdgeS005G023082P04LogK)) = q11EdgeS005G023082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P04LogY_exact : logCoordinate q11EdgeS005G023082P04LogDown = q11EdgeS005G023082P04LogY := by
  have hBridge1 : q11EdgeS005G023082P04LogDown = N3.frac (129333876799) (137438953472) := by simp only [q11EdgeS005G023082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((129333876799 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-8105076673 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P04LogDown - (1 : Rat)) = N3.frac (-8105076673) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((129333876799 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (266772830271 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P04LogDown + (1 : Rat)) = N3.frac (266772830271) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-8105076673 : Int) * 137438953472 * (266772830271 : Int) = (-8105076673 : Int) * 137438953472 * (266772830271 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P04LogDown - (1 : Rat)) / (q11EdgeS005G023082P04LogDown + (1 : Rat))) = N3.frac (-8105076673) (266772830271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P04LogDown = ((q11EdgeS005G023082P04LogDown - (1 : Rat)) / (q11EdgeS005G023082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P04LogDown = N3.frac (-8105076673) (266772830271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-8105076673 : Int) * 266772830271 = (-8105076673 : Int) * 266772830271 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P04LogDown = q11EdgeS005G023082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P04LogH0 : Rat := ((234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004 : Rat) / 234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795)
def q11EdgeS005G023082P04LogH1 : Rat := ((1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321 : Rat) / 3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995)
def q11EdgeS005G023082P04LogH2 : Rat := ((9257751165282055365014616458100978302684241934689884363570711696120864 : Rat) / 46258234458116824263128277296254908074830211188436336198707722424257195)
def q11EdgeS005G023082P04LogH3 : Rat := ((18584450974615145961806176296400725066800421565 : Rat) / 129997756081984062897217146134713226686851245679)
def q11EdgeS005G023082P04LogH4 : Rat := ((29016163077395347852156 : Rat) / 260948390892932504422617)
def q11EdgeS005G023082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P04LogP1 : Rat := ((65692267875208748929 : Rat) / 71167742970799773933441)
def q11EdgeS005G023082P04LogP2 : Rat := ((4315474058588183396750018287865358647041 : Rat) / 5064847639557820632359109589664151689098100481)
def q11EdgeS005G023082P04LogP3 : Rat := ((283493277865289238596787172313727150572687255421645697769089 : Rat) / 360453774998312916336064498412375907076599048221581840509410824085121)
def q11EdgeS005G023082P04LogP4 : Rat := ((18623316350347567744388010572829452300142859836437565452409502465542630018055681 : Rat) / 25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361)
def q11EdgeS005G023082P04LogP5 : Rat := ((1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649 : Rat) / 1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201)
def q11EdgeS005G023082P04LogP6 : Rat := ((80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921 : Rat) / 129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641)
theorem q11EdgeS005G023082P04LogH6_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 6 0 = q11EdgeS005G023082P04LogH6 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P04LogH5_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 5 1 = q11EdgeS005G023082P04LogH5 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65692267875208748929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 71167742970799773933441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH6)) = q11EdgeS005G023082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 5 0 q11EdgeS005G023082P04LogH6 q11EdgeS005G023082P04LogH5 q11EdgeS005G023082P04LogH6_exact hBridge32
theorem q11EdgeS005G023082P04LogH4_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 4 2 = q11EdgeS005G023082P04LogH4 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH4 = N3.frac (29016163077395347852156) (260948390892932504422617) := by simp only [q11EdgeS005G023082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (782845172678797513267851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65692267875208748929 : Int) * (1 : Int) * (782845172678797513267851 : Int) = (65692267875208748929 : Int) * 71167742970799773933441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH5) = N3.frac (65692267875208748929) (782845172678797513267851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (782845172678797513267851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (260948390892932504422617 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 782845172678797513267851 + (65692267875208748929 : Int) * 9) * (260948390892932504422617 : Int) = (29016163077395347852156 : Int) * 9 * 782845172678797513267851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH5)) = N3.frac (29016163077395347852156) (260948390892932504422617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260948390892932504422617 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (260948390892932504422617 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29016163077395347852156 : Int) * 260948390892932504422617 = (29016163077395347852156 : Int) * 260948390892932504422617 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH5)) = q11EdgeS005G023082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 4 1 q11EdgeS005G023082P04LogH5 q11EdgeS005G023082P04LogH4 q11EdgeS005G023082P04LogH5_exact hBridge32
theorem q11EdgeS005G023082P04LogH3_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 3 3 = q11EdgeS005G023082P04LogH3 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH3 = N3.frac (18584450974615145961806176296400725066800421565) (129997756081984062897217146134713226686851245679) := by simp only [q11EdgeS005G023082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P04LogH4 = N3.frac (29016163077395347852156) (260948390892932504422617) := by simp only [q11EdgeS005G023082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (260948390892932504422617 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18571108011712008985316735162101889526693035097 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65692267875208748929 : Int) * (29016163077395347852156 : Int) * (18571108011712008985316735162101889526693035097 : Int) = (1906137557590996641348733471262220015340924 : Int) * 71167742970799773933441 * 260948390892932504422617 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH4) = N3.frac (1906137557590996641348733471262220015340924) (18571108011712008985316735162101889526693035097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18571108011712008985316735162101889526693035097 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (129997756081984062897217146134713226686851245679 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18571108011712008985316735162101889526693035097 + (1906137557590996641348733471262220015340924 : Int) * 7) * (129997756081984062897217146134713226686851245679 : Int) = (18584450974615145961806176296400725066800421565 : Int) * 7 * 18571108011712008985316735162101889526693035097 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH4)) = N3.frac (18584450974615145961806176296400725066800421565) (129997756081984062897217146134713226686851245679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129997756081984062897217146134713226686851245679 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129997756081984062897217146134713226686851245679 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18584450974615145961806176296400725066800421565 : Int) * 129997756081984062897217146134713226686851245679 = (18584450974615145961806176296400725066800421565 : Int) * 129997756081984062897217146134713226686851245679 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH4)) = q11EdgeS005G023082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 3 2 q11EdgeS005G023082P04LogH4 q11EdgeS005G023082P04LogH3 q11EdgeS005G023082P04LogH4_exact hBridge32
theorem q11EdgeS005G023082P04LogH2_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 2 4 = q11EdgeS005G023082P04LogH2 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH2 = N3.frac (9257751165282055365014616458100978302684241934689884363570711696120864) (46258234458116824263128277296254908074830211188436336198707722424257195) := by simp only [q11EdgeS005G023082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P04LogH3 = N3.frac (18584450974615145961806176296400725066800421565) (129997756081984062897217146134713226686851245679) := by simp only [q11EdgeS005G023082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129997756081984062897217146134713226686851245679 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9251646891623364852625655459250981614966042237687267239741544484851439 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65692267875208748929 : Int) * (18584450974615145961806176296400725066800421565 : Int) * (9251646891623364852625655459250981614966042237687267239741544484851439 : Int) = (1220854731738102477792199769999337543639939400523424765833442253885 : Int) * 71167742970799773933441 * 129997756081984062897217146134713226686851245679 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH3) = N3.frac (1220854731738102477792199769999337543639939400523424765833442253885) (9251646891623364852625655459250981614966042237687267239741544484851439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9251646891623364852625655459250981614966042237687267239741544484851439 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46258234458116824263128277296254908074830211188436336198707722424257195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9251646891623364852625655459250981614966042237687267239741544484851439 + (1220854731738102477792199769999337543639939400523424765833442253885 : Int) * 5) * (46258234458116824263128277296254908074830211188436336198707722424257195 : Int) = (9257751165282055365014616458100978302684241934689884363570711696120864 : Int) * 5 * 9251646891623364852625655459250981614966042237687267239741544484851439 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH3)) = N3.frac (9257751165282055365014616458100978302684241934689884363570711696120864) (46258234458116824263128277296254908074830211188436336198707722424257195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46258234458116824263128277296254908074830211188436336198707722424257195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46258234458116824263128277296254908074830211188436336198707722424257195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9257751165282055365014616458100978302684241934689884363570711696120864 : Int) * 46258234458116824263128277296254908074830211188436336198707722424257195 = (9257751165282055365014616458100978302684241934689884363570711696120864 : Int) * 46258234458116824263128277296254908074830211188436336198707722424257195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH3)) = q11EdgeS005G023082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 2 3 q11EdgeS005G023082P04LogH3 q11EdgeS005G023082P04LogH2 q11EdgeS005G023082P04LogH3_exact hBridge32
theorem q11EdgeS005G023082P04LogH1_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 1 5 = q11EdgeS005G023082P04LogH1 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH1 = N3.frac (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321) (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995) := by simp only [q11EdgeS005G023082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P04LogH2 = N3.frac (9257751165282055365014616458100978302684241934689884363570711696120864) (46258234458116824263128277296254908074830211188436336198707722424257195) := by simp only [q11EdgeS005G023082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46258234458116824263128277296254908074830211188436336198707722424257195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65692267875208748929 : Int) * (9257751165282055365014616458100978302684241934689884363570711696120864 : Int) * (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) = (608162669471734726609822218696318685714470405309493711993504485553996628946777003814554656 : Int) * 71167742970799773933441 * 46258234458116824263128277296254908074830211188436336198707722424257195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH2) = N3.frac (608162669471734726609822218696318685714470405309493711993504485553996628946777003814554656) (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 + (608162669471734726609822218696318685714470405309493711993504485553996628946777003814554656 : Int) * 3) * (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) = (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321 : Int) * 3 * 3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH2)) = N3.frac (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321) (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321 : Int) * 3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 = (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321 : Int) * 3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH2)) = q11EdgeS005G023082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 1 4 q11EdgeS005G023082P04LogH2 q11EdgeS005G023082P04LogH1 q11EdgeS005G023082P04LogH2_exact hBridge32
theorem q11EdgeS005G023082P04LogH0_exact : hsum (q11EdgeS005G023082P04LogY ^ 2) 0 6 = q11EdgeS005G023082P04LogH0 := by
  have hBridge1 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge8 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P04LogH0 = N3.frac (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004) (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795) := by simp only [q11EdgeS005G023082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P04LogH1 = N3.frac (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321) (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995) := by simp only [q11EdgeS005G023082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65692267875208748929 : Int) * (1097972876068888904565802150375088748748139123918197574234838334985384835254786686016413007321 : Int) * (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) = (72128328294430827534302415715739456218578022960783178766671120086410805304436533168785998086394853604574927909209 : Int) * 71167742970799773933441 * 3292094140198251509517576984469177290187273960538664241568534491499492515877519727037795357995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH1) = N3.frac (72128328294430827534302415715739456218578022960783178766671120086410805304436533168785998086394853604574927909209) (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 + (72128328294430827534302415715739456218578022960783178766671120086410805304436533168785998086394853604574927909209 : Int) * 1) * (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) = (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004 : Int) * 1 * 234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH1)) = N3.frac (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004) (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004 : Int) * 234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 = (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004 : Int) * 234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P04LogY ^ 2) * q11EdgeS005G023082P04LogH1)) = q11EdgeS005G023082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 0 5 q11EdgeS005G023082P04LogH1 q11EdgeS005G023082P04LogH0 q11EdgeS005G023082P04LogH1_exact hBridge32
theorem q11EdgeS005G023082P04LogP0_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P04LogP0 := by
  have hBridge1 : q11EdgeS005G023082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P04LogP1_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P04LogP1 := by
  have hBridge1 : q11EdgeS005G023082P04LogP1 = N3.frac (65692267875208748929) (71167742970799773933441) := by simp only [q11EdgeS005G023082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge10 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (65692267875208748929 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 1 * 71167742970799773933441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogP0 * (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65692267875208748929 : Int) * 71167742970799773933441 = (65692267875208748929 : Int) * 71167742970799773933441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P04LogP0 * (q11EdgeS005G023082P04LogY ^ 2)) = q11EdgeS005G023082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 0 q11EdgeS005G023082P04LogP0 q11EdgeS005G023082P04LogP1 q11EdgeS005G023082P04LogP0_exact hBridge19
theorem q11EdgeS005G023082P04LogP2_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P04LogP2 := by
  have hBridge1 : q11EdgeS005G023082P04LogP2 = N3.frac (4315474058588183396750018287865358647041) (5064847639557820632359109589664151689098100481) := by simp only [q11EdgeS005G023082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P04LogP1 = N3.frac (65692267875208748929) (71167742970799773933441) := by simp only [q11EdgeS005G023082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge10 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge9.trans hBridge8
  have hInt11 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5064847639557820632359109589664151689098100481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65692267875208748929 : Int) * (65692267875208748929 : Int) * (5064847639557820632359109589664151689098100481 : Int) = (4315474058588183396750018287865358647041 : Int) * 71167742970799773933441 * 71167742970799773933441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogP1 * (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (4315474058588183396750018287865358647041) (5064847639557820632359109589664151689098100481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5064847639557820632359109589664151689098100481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5064847639557820632359109589664151689098100481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4315474058588183396750018287865358647041 : Int) * 5064847639557820632359109589664151689098100481 = (4315474058588183396750018287865358647041 : Int) * 5064847639557820632359109589664151689098100481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P04LogP1 * (q11EdgeS005G023082P04LogY ^ 2)) = q11EdgeS005G023082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 1 q11EdgeS005G023082P04LogP1 q11EdgeS005G023082P04LogP2 q11EdgeS005G023082P04LogP1_exact hBridge19
theorem q11EdgeS005G023082P04LogP3_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P04LogP3 := by
  have hBridge1 : q11EdgeS005G023082P04LogP3 = N3.frac (283493277865289238596787172313727150572687255421645697769089) (360453774998312916336064498412375907076599048221581840509410824085121) := by simp only [q11EdgeS005G023082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P04LogP2 = N3.frac (4315474058588183396750018287865358647041) (5064847639557820632359109589664151689098100481) := by simp only [q11EdgeS005G023082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge10 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge9.trans hBridge8
  have hInt11 : (5064847639557820632359109589664151689098100481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (360453774998312916336064498412375907076599048221581840509410824085121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4315474058588183396750018287865358647041 : Int) * (65692267875208748929 : Int) * (360453774998312916336064498412375907076599048221581840509410824085121 : Int) = (283493277865289238596787172313727150572687255421645697769089 : Int) * 5064847639557820632359109589664151689098100481 * 71167742970799773933441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogP2 * (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (283493277865289238596787172313727150572687255421645697769089) (360453774998312916336064498412375907076599048221581840509410824085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (360453774998312916336064498412375907076599048221581840509410824085121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (360453774998312916336064498412375907076599048221581840509410824085121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (283493277865289238596787172313727150572687255421645697769089 : Int) * 360453774998312916336064498412375907076599048221581840509410824085121 = (283493277865289238596787172313727150572687255421645697769089 : Int) * 360453774998312916336064498412375907076599048221581840509410824085121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P04LogP2 * (q11EdgeS005G023082P04LogY ^ 2)) = q11EdgeS005G023082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 2 q11EdgeS005G023082P04LogP2 q11EdgeS005G023082P04LogP3 q11EdgeS005G023082P04LogP2_exact hBridge19
theorem q11EdgeS005G023082P04LogP4_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P04LogP4 := by
  have hBridge1 : q11EdgeS005G023082P04LogP4 = N3.frac (18623316350347567744388010572829452300142859836437565452409502465542630018055681) (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361) := by simp only [q11EdgeS005G023082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P04LogP3 = N3.frac (283493277865289238596787172313727150572687255421645697769089) (360453774998312916336064498412375907076599048221581840509410824085121) := by simp only [q11EdgeS005G023082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge10 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge9.trans hBridge8
  have hInt11 : (360453774998312916336064498412375907076599048221581840509410824085121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (283493277865289238596787172313727150572687255421645697769089 : Int) * (65692267875208748929 : Int) * (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 : Int) = (18623316350347567744388010572829452300142859836437565452409502465542630018055681 : Int) * 360453774998312916336064498412375907076599048221581840509410824085121 * 71167742970799773933441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogP3 * (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (18623316350347567744388010572829452300142859836437565452409502465542630018055681) (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18623316350347567744388010572829452300142859836437565452409502465542630018055681 : Int) * 25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 = (18623316350347567744388010572829452300142859836437565452409502465542630018055681 : Int) * 25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P04LogP3 * (q11EdgeS005G023082P04LogY ^ 2)) = q11EdgeS005G023082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 3 q11EdgeS005G023082P04LogP3 q11EdgeS005G023082P04LogP4 q11EdgeS005G023082P04LogP3_exact hBridge19
theorem q11EdgeS005G023082P04LogP5_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P04LogP5 := by
  have hBridge1 : q11EdgeS005G023082P04LogP5 = N3.frac (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649) (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201) := by simp only [q11EdgeS005G023082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P04LogP4 = N3.frac (18623316350347567744388010572829452300142859836437565452409502465542630018055681) (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361) := by simp only [q11EdgeS005G023082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge10 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge9.trans hBridge8
  have hInt11 : (25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18623316350347567744388010572829452300142859836437565452409502465542630018055681 : Int) * (65692267875208748929 : Int) * (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 : Int) = (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649 : Int) * 25652681611934427346890210268590991871589147744457123960274294738957084539305348522372431361 * 71167742970799773933441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogP4 * (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649) (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649 : Int) * 1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 = (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649 : Int) * 1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P04LogP4 * (q11EdgeS005G023082P04LogY ^ 2)) = q11EdgeS005G023082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 4 q11EdgeS005G023082P04LogP4 q11EdgeS005G023082P04LogP5 q11EdgeS005G023082P04LogP4_exact hBridge19
theorem q11EdgeS005G023082P04LogP6_exact : (q11EdgeS005G023082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P04LogP6 := by
  have hBridge1 : q11EdgeS005G023082P04LogP6 = N3.frac (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921) (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641) := by simp only [q11EdgeS005G023082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P04LogP5 = N3.frac (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649) (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201) := by simp only [q11EdgeS005G023082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge10 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge9.trans hBridge8
  have hInt11 : (1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1223407886411787366961609962033040520158038473811146643950384057125457292487234766337660249071115649 : Int) * (65692267875208748929 : Int) * (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 : Int) = (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921 : Int) * 1825643451469910955993707922492526594820302298784840351257302865815003738482501785786564295671122478788725755043201 * 71167742970799773933441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P04LogP5 * (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921) (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921 : Int) * 129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 = (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921 : Int) * 129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P04LogP5 * (q11EdgeS005G023082P04LogY ^ 2)) = q11EdgeS005G023082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04LogY ^ 2) 5 q11EdgeS005G023082P04LogP5 q11EdgeS005G023082P04LogP6 q11EdgeS005G023082P04LogP5_exact hBridge19
def q11EdgeS005G023082P04LogPositive : QI := ⟨((-8353895665 : Rat) / 137438953472), ((-33415582659 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082P04LogPositive_exact : logPos q11EdgeS005G023082P04LogArgument q11EdgeS005G023082P04LogK = q11EdgeS005G023082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P04LogArgument q11EdgeS005G023082P04LogK q11EdgeS005G023082P04LogDown q11EdgeS005G023082P04LogUp q11EdgeS005G023082P04LogY q11EdgeS005G023082P04LogH0 q11EdgeS005G023082P04LogP6 q11EdgeS005G023082P04LogPositive
    q11EdgeS005G023082P04LogDown_exact q11EdgeS005G023082P04LogUp_exact q11EdgeS005G023082P04LogY_exact q11EdgeS005G023082P04LogH0_exact q11EdgeS005G023082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P04LogDown = N3.frac (129333876799) (137438953472) := by simp only [q11EdgeS005G023082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P04LogUp = N3.frac (1034671014393) (1099511627776) := by simp only [q11EdgeS005G023082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P04LogY = N3.frac (-8105076673) (266772830271) := by simp only [q11EdgeS005G023082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P04LogH0 = N3.frac (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004) (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795) := by simp only [q11EdgeS005G023082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P04LogP6 = N3.frac (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921) (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641) := by simp only [q11EdgeS005G023082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (129333876799 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (266772830271 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-8105076673 : Int) * 1 < (0 : Int) * 266772830271 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P04LogY) = N3.frac (8105076673) (266772830271) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8105076673) (266772830271))
  have hInt18 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-8105076673 : Int) * (234363037933599670180060152468923319124824039700348628256787205566345223910558832375777870609213779631491046825120004 : Int) * (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) = (-1899530391769032809696899251512693751264346099404921576851634633760640428182432230683034389304350904161360619830630854846066692 : Int) * 266772830271 * 234290909605305239352525850053207579668605461677387845078020534446258813105254395842609084611127384777886471897210795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0) = N3.frac (-1899530391769032809696899251512693751264346099404921576851634633760640428182432230683034389304350904161360619830630854846066692) (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1899530391769032809696899251512693751264346099404921576851634633760640428182432230683034389304350904161360619830630854846066692 : Int) * (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) = (-3799060783538065619393798503025387502528692198809843153703269267521280856364864461366068778608701808322721239661261709692133384 : Int) * 1 * 62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) = N3.frac (-3799060783538065619393798503025387502528692198809843153703269267521280856364864461366068778608701808322721239661261709692133384) (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34660973220018123385883285646833066175572939446437378498237236155330902310461145774299815170633991358078599290472001566126411643892727944627225467711 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8105076673 : Int) * (80368438594806093354001620732972043514641328627354610937444749100001429941007265316708559786363500968571944511563889921 : Int) * (34660973220018123385883285646833066175572939446437378498237236155330902310461145774299815170633991358078599290472001566126411643892727944627225467711 : Int) = (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * 266772830271 * 129926923910534393649190080443733922886078939689285396276828092892032854832781292287584477627270355534663454822510243300362093506653584641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) = N3.frac (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833) (34660973220018123385883285646833066175572939446437378498237236155330902310461145774299815170633991358078599290472001566126411643892727944627225467711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (266772830271 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-8105076673 : Int) * (-8105076673 : Int) * (71167742970799773933441 : Int) = (65692267875208748929 : Int) * 266772830271 * 266772830271 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) = N3.frac (65692267875208748929) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P04LogY ^ 2) = (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogY) := pow_two q11EdgeS005G023082P04LogY
  have hBridge39 : (q11EdgeS005G023082P04LogY ^ 2) = N3.frac (65692267875208748929) (71167742970799773933441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 71167742970799773933441 - (65692267875208748929 : Int) * 1) * (71167742970799773933441 : Int) = (71102050702924565184512 : Int) * 1 * 71167742970799773933441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2)) = N3.frac (71102050702924565184512) (71167742970799773933441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (34660973220018123385883285646833066175572939446437378498237236155330902310461145774299815170633991358078599290472001566126411643892727944627225467711 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (71167742970799773933441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (34628978978771508239016998036932798002552867390271882124913299847866419533553131757980192110867293945063352127771989602353019850407138766168524849152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (71102050702924565184512 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * 71167742970799773933441 * (34628978978771508239016998036932798002552867390271882124913299847866419533553131757980192110867293945063352127771989602353019850407138766168524849152 : Int) = (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * 34660973220018123385883285646833066175572939446437378498237236155330902310461145774299815170633991358078599290472001566126411643892727944627225467711 * (71102050702924565184512 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))) = N3.frac (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833) (34628978978771508239016998036932798002552867390271882124913299847866419533553131757980192110867293945063352127771989602353019850407138766168524849152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (34628978978771508239016998036932798002552867390271882124913299847866419533553131757980192110867293945063352127771989602353019850407138766168524849152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * (17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 : Int) = (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * 1 * 34628978978771508239016998036932798002552867390271882124913299847866419533553131757980192110867293945063352127771989602353019850407138766168524849152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2)))) = N3.frac (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833) (17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G023082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G023082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1034671014393 : Int) * 137438953472 - (129333876799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P04LogUp - q11EdgeS005G023082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1034671014392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (129333876799 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1034671014392 : Int) = (1 : Int) * 1099511627776 * (129333876799 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P04LogUp - q11EdgeS005G023082P04LogDown) / q11EdgeS005G023082P04LogDown) = N3.frac (1) (1034671014392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3799060783538065619393798503025387502528692198809843153703269267521280856364864461366068778608701808322721239661261709692133384 : Int) * 17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 - (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * 62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445) * (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) = (-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617 : Int) * 62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 * 17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) = N3.frac (-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617) (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617 : Int) * 1 + (0 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) * (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) = (-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogK : Rat) * L2.lo)) = N3.frac (-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617) (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3799060783538065619393798503025387502528692198809843153703269267521280856364864461366068778608701808322721239661261709692133384 : Int) * 17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 + (651392356900195766201778867407004871851660366619298966808074098156759334081501752241976505063880675198985373582926862947836912833 : Int) * 62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445) * (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) = (-405181518681923801676381548490504420227110800122340731048076921068562832438381478910537201517679705191286517591007952360406573897645752938422100982207 : Int) * 62502449062174298218938408531384341970063595255325382553637214788484511319465941400397001358766963857311216801541626772843975445 * 17314489489385754119508499018466399001276433695135941062456649923933209766776565878990096055433646972531676063885994801176509925203569383084262424576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) = N3.frac (-405181518681923801676381548490504420227110800122340731048076921068562832438381478910537201517679705191286517591007952360406573897645752938422100982207) (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1034671014392 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-405181518681923801676381548490504420227110800122340731048076921068562832438381478910537201517679705191286517591007952360406573897645752938422100982207 : Int) * 1034671014392 + (1 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) * (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) = (-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 * 1034671014392 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogUp - q11EdgeS005G023082P04LogDown) / q11EdgeS005G023082P04LogDown)) = N3.frac (-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927) (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927 : Int) * 1 + (0 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) * (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Int) = (-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogUp - q11EdgeS005G023082P04LogDown) / q11EdgeS005G023082P04LogDown)) + ((q11EdgeS005G023082P04LogK : Rat) * L2.hi)) = N3.frac (-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927) (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Nat) := by decide +kernel
  have hInt114 : (-66831165320 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 ≤ (-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-405181518681923802177953663303655160202480528025734482373855403365423036880598534491241888760436054417608426490196072263625311556499437408256523863617 : Int) * 1099511627776 < ((-66831165320 : Int)+1) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogK : Rat) * L2.lo))) = N3.frac (-66831165320) 1099511627776 := root129_rdn_cert (-66831165320 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 : Nat) := by decide +kernel
  have hInt118 : ((-66831165318 : Int)-1) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 < (-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-405181518675481098284974880934454223927576804801511050584193642158805373157619834106065648881666323697229597447351175880648485672717683447696451860927 : Int) * 1099511627776 ≤ (-66831165318 : Int) * 6666078453413515336010772122109563615491426972627337309045810220714285760208977863411186981341954084424695284596107998452956321203374212487441033461760 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogUp - q11EdgeS005G023082P04LogDown) / q11EdgeS005G023082P04LogDown)) + ((q11EdgeS005G023082P04LogK : Rat) * L2.hi))) = N3.frac (-66831165318) 1099511627776 := root129_rup_cert (-66831165318 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P04LogPositive.lo = N3.frac (-8353895665) (137438953472) := by simp only [q11EdgeS005G023082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P04LogPositive.hi = N3.frac (-33415582659) (549755813888) := by simp only [q11EdgeS005G023082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-66831165320 : Int) * 137438953472 = (-8353895665 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogK : Rat) * L2.lo))) = q11EdgeS005G023082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-66831165318 : Int) * 549755813888 = (-33415582659 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P04LogY * q11EdgeS005G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P04LogY) * q11EdgeS005G023082P04LogP6) / ((1 : Rat) - (q11EdgeS005G023082P04LogY ^ 2))))) + ((q11EdgeS005G023082P04LogUp - q11EdgeS005G023082P04LogDown) / q11EdgeS005G023082P04LogDown)) + ((q11EdgeS005G023082P04LogK : Rat) * L2.hi))) = q11EdgeS005G023082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P04LogValue : QI := ⟨((-8353895665 : Rat) / 137438953472), ((-33415582659 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082P04LogValue_exact : logI q11EdgeS005G023082P04LogArgument = q11EdgeS005G023082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P04LogArgument q11EdgeS005G023082P04LogK q11EdgeS005G023082P04LogPositive q11EdgeS005G023082P04LogValue q11EdgeS005G023082P04LogK_exact q11EdgeS005G023082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P04LogArgument = N3.frac (976321096934017884455461449976839178066946281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (976321096934017884455461449976839178066946281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P04LogPositive.lo = N3.frac (-8353895665) (137438953472) := by simp only [q11EdgeS005G023082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P04LogPositive.hi = N3.frac (-33415582659) (549755813888) := by simp only [q11EdgeS005G023082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P04LogValue.lo = N3.frac (-8353895665) (137438953472) := by simp only [q11EdgeS005G023082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P04LogValue.hi = N3.frac (-33415582659) (549755813888) := by simp only [q11EdgeS005G023082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-8353895665 : Int) * 137438953472 = (-8353895665 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P04LogPositive.lo = q11EdgeS005G023082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-33415582659 : Int) * 549755813888 = (-33415582659 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P04LogPositive.hi = q11EdgeS005G023082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P04AtanMagnitude : Rat := ((16212734698159836340909 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082P04AtanReduced : Rat := ((16212734698159836340909 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082P04AtanRatio : Rat := ((5714641431969672681818 : Rat) / 69634390626859836340909)
def q11EdgeS005G023082P04AtanDown : Rat := ((45116462185 : Rat) / 549755813888)
def q11EdgeS005G023082P04AtanUp : Rat := ((90232924371 : Rat) / 1099511627776)
def q11EdgeS005G023082P04AtanIndex : Nat := 2
theorem q11EdgeS005G023082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P04AtanArgument = q11EdgeS005G023082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P04AtanArgument = N3.frac (-16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-16212734698159836340909 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P04AtanArgument) = N3.frac (16212734698159836340909) (26710827964350000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-16212734698159836340909) (26710827964350000000000))
  have hBridge8 : q11EdgeS005G023082P04AtanMagnitude = N3.frac (16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16212734698159836340909 : Int) * 26710827964350000000000 = (16212734698159836340909 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P04AtanArgument) = q11EdgeS005G023082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P04AtanMagnitude = q11EdgeS005G023082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P04AtanMagnitude = N3.frac (16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (16212734698159836340909 : Int) * 1 ≤ (1 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P04AtanReduced = N3.frac (16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16212734698159836340909 : Int) * 26710827964350000000000 = (16212734698159836340909 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P04AtanMagnitude = q11EdgeS005G023082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P04AtanIndex_exact : atIdx q11EdgeS005G023082P04AtanReduced = q11EdgeS005G023082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P04AtanReduced = N3.frac (16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 26710827964350000000000 ≤ (16212734698159836340909 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 26710827964350000000000 ≤ (16212734698159836340909 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (16212734698159836340909 : Int) * 8 < (5 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G023082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G023082P04AtanIndex]
theorem q11EdgeS005G023082P04AtanRatio_exact : (q11EdgeS005G023082P04AtanReduced - (q11EdgeS005G023082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P04AtanReduced * ((q11EdgeS005G023082P04AtanIndex : Rat) / 4)) = q11EdgeS005G023082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P04AtanReduced = N3.frac (16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G023082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16212734698159836340909 : Int) * 2 - (1 : Int) * 26710827964350000000000) * (26710827964350000000000 : Int) = (2857320715984836340909 : Int) * 26710827964350000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P04AtanReduced - ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2857320715984836340909) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16212734698159836340909 : Int) * (1 : Int) * (53421655928700000000000 : Int) = (16212734698159836340909 : Int) * 26710827964350000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P04AtanReduced * ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (16212734698159836340909) (53421655928700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 53421655928700000000000 + (16212734698159836340909 : Int) * 1) * (53421655928700000000000 : Int) = (69634390626859836340909 : Int) * 1 * 53421655928700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P04AtanReduced * ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69634390626859836340909) (53421655928700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (53421655928700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (69634390626859836340909 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69634390626859836340909 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2857320715984836340909 : Int) * 53421655928700000000000 * (69634390626859836340909 : Int) = (5714641431969672681818 : Int) * 26710827964350000000000 * (69634390626859836340909 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P04AtanReduced - ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P04AtanReduced * ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5714641431969672681818) (69634390626859836340909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P04AtanRatio = N3.frac (5714641431969672681818) (69634390626859836340909) := by simp only [q11EdgeS005G023082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (69634390626859836340909 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (69634390626859836340909 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5714641431969672681818 : Int) * 69634390626859836340909 = (5714641431969672681818 : Int) * 69634390626859836340909 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P04AtanReduced - ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P04AtanReduced * ((q11EdgeS005G023082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P04AtanDown_exact : rdn q11EdgeS005G023082P04AtanRatio = q11EdgeS005G023082P04AtanDown := by
  have hBridge1 : q11EdgeS005G023082P04AtanRatio = N3.frac (5714641431969672681818) (69634390626859836340909) := by simp only [q11EdgeS005G023082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69634390626859836340909 : Nat) := by decide +kernel
  have hInt3 : (90232924370 : Int) * 69634390626859836340909 ≤ (5714641431969672681818 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5714641431969672681818 : Int) * 1099511627776 < ((90232924370 : Int)+1) * 69634390626859836340909 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P04AtanRatio) = N3.frac (90232924370) 1099511627776 := root129_rdn_cert (90232924370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (90232924370 : Int) * 549755813888 = (45116462185 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P04AtanRatio) = q11EdgeS005G023082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P04AtanUp_exact : rup q11EdgeS005G023082P04AtanRatio = q11EdgeS005G023082P04AtanUp := by
  have hBridge1 : q11EdgeS005G023082P04AtanRatio = N3.frac (5714641431969672681818) (69634390626859836340909) := by simp only [q11EdgeS005G023082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69634390626859836340909 : Nat) := by decide +kernel
  have hInt3 : ((90232924371 : Int)-1) * 69634390626859836340909 < (5714641431969672681818 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5714641431969672681818 : Int) * 1099511627776 ≤ (90232924371 : Int) * 69634390626859836340909 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P04AtanRatio) = N3.frac (90232924371) 1099511627776 := root129_rup_cert (90232924371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P04AtanUp = N3.frac (90232924371) (1099511627776) := by simp only [q11EdgeS005G023082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (90232924371 : Int) * 1099511627776 = (90232924371 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P04AtanRatio) = q11EdgeS005G023082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P04AtanH0 : Rat := ((1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G023082P04AtanH1 : Rat := ((1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G023082P04AtanH2 : Rat := ((19040084985702068392306015909369349061941181292693887794050035273267699637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G023082P04AtanH3 : Rat := ((8995932724035776511168444688464207837347601662239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G023082P04AtanH4 : Rat := ((3306226547499415415673959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G023082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P04AtanP1 : Rat := ((2035495160090534974225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G023082P04AtanP2 : Rat := ((4143240546751992603699621083557921414350625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G023082P04AtanP3 : Rat := ((8433546080004542841294543367259440453013234717017809379487640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G023082P04AtanP4 : Rat := ((17166442228249750608446252232486203255804624832735196154438778313044751787690437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G023082P04AtanP5 : Rat := ((34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G023082P04AtanP6 : Rat := ((71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G023082P04AtanH6_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 6 0 = q11EdgeS005G023082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P04AtanH5_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 5 1 = q11EdgeS005G023082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2035495160090534974225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH6)) = q11EdgeS005G023082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P04AtanDown ^ 2) 5 0 q11EdgeS005G023082P04AtanH6 q11EdgeS005G023082P04AtanH5 q11EdgeS005G023082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7094c0cf8fa61e3 : q11EdgeS005G023082P04AtanH4 = N3.frac (3306226547499415415673959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanH4_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 4 2 = q11EdgeS005G023082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH4 = N3.frac (3306226547499415415673959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7094c0cf8fa61e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2035495160090534974225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2035495160090534974225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH5) = N3.frac (-2035495160090534974225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2035495160090534974225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306226547499415415673959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH5)) = N3.frac (3306226547499415415673959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306226547499415415673959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306226547499415415673959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH5)) = q11EdgeS005G023082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P04AtanDown ^ 2) 4 1 q11EdgeS005G023082P04AtanH5 q11EdgeS005G023082P04AtanH4 q11EdgeS005G023082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43a6578af308c8cf : q11EdgeS005G023082P04AtanH3 = N3.frac (8995932724035776511168444688464207837347601662239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanH3_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 3 3 = q11EdgeS005G023082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH3 = N3.frac (8995932724035776511168444688464207837347601662239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_43a6578af308c8cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P04AtanH4 = N3.frac (3306226547499415415673959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7094c0cf8fa61e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2035495160090534974225 : Int) * (3306226547499415415673959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6729808135597899316693601995399049539068706775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH4) = N3.frac (-6729808135597899316693601995399049539068706775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6729808135597899316693601995399049539068706775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8995932724035776511168444688464207837347601662239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH4)) = N3.frac (8995932724035776511168444688464207837347601662239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8995932724035776511168444688464207837347601662239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8995932724035776511168444688464207837347601662239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH4)) = q11EdgeS005G023082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P04AtanDown ^ 2) 3 2 q11EdgeS005G023082P04AtanH4 q11EdgeS005G023082P04AtanH3 q11EdgeS005G023082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd58bbdcee190db4 : q11EdgeS005G023082P04AtanH2 = N3.frac (19040084985702068392306015909369349061941181292693887794050035273267699637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanH2_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 2 4 = q11EdgeS005G023082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH2 = N3.frac (19040084985702068392306015909369349061941181292693887794050035273267699637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd58bbdcee190db4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P04AtanH3 = N3.frac (8995932724035776511168444688464207837347601662239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_43a6578af308c8cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2035495160090534974225 : Int) * (8995932724035776511168444688464207837347601662239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18311177520274885292625468172513098450658555632484747372096375020789775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH3) = N3.frac (-18311177520274885292625468172513098450658555632484747372096375020789775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18311177520274885292625468172513098450658555632484747372096375020789775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19040084985702068392306015909369349061941181292693887794050035273267699637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH3)) = N3.frac (19040084985702068392306015909369349061941181292693887794050035273267699637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19040084985702068392306015909369349061941181292693887794050035273267699637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19040084985702068392306015909369349061941181292693887794050035273267699637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH3)) = q11EdgeS005G023082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P04AtanDown ^ 2) 2 3 q11EdgeS005G023082P04AtanH3 q11EdgeS005G023082P04AtanH2 q11EdgeS005G023082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e009d4ea3aab0269 : q11EdgeS005G023082P04AtanH1 = N3.frac (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanH1_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 1 5 = q11EdgeS005G023082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH1 = N3.frac (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e009d4ea3aab0269
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P04AtanH2 = N3.frac (19040084985702068392306015909369349061941181292693887794050035273267699637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd58bbdcee190db4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2035495160090534974225 : Int) * (19040084985702068392306015909369349061941181292693887794050035273267699637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7751200167221804603590044575566184201319801735857764948634403381763008409454577787632167371265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH2) = N3.frac (-7751200167221804603590044575566184201319801735857764948634403381763008409454577787632167371265) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7751200167221804603590044575566184201319801735857764948634403381763008409454577787632167371265 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH2)) = N3.frac (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH2)) = q11EdgeS005G023082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P04AtanDown ^ 2) 1 4 q11EdgeS005G023082P04AtanH2 q11EdgeS005G023082P04AtanH1 q11EdgeS005G023082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a78e0f99d0fe8bc9 : q11EdgeS005G023082P04AtanH0 = N3.frac (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanH0_exact : hsum (-q11EdgeS005G023082P04AtanDown ^ 2) 0 6 = q11EdgeS005G023082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge8 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (-2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P04AtanH0 = N3.frac (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a78e0f99d0fe8bc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P04AtanH1 = N3.frac (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e009d4ea3aab0269
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2035495160090534974225 : Int) * (1919643351777036902557542823100865606709714357109403132933266422426568072275420293522150028262911 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3907424751642130875671596681834469110336857701157354643952512663985042290726595496808778848698088335286125668908468975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH1) = N3.frac (-3907424751642130875671596681834469110336857701157354643952512663985042290726595496808778848698088335286125668908468975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3907424751642130875671596681834469110336857701157354643952512663985042290726595496808778848698088335286125668908468975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH1)) = N3.frac (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P04AtanDown ^ 2)) * q11EdgeS005G023082P04AtanH1)) = q11EdgeS005G023082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P04AtanDown ^ 2) 0 5 q11EdgeS005G023082P04AtanH1 q11EdgeS005G023082P04AtanH0 q11EdgeS005G023082P04AtanH1_exact hBridge33
theorem q11EdgeS005G023082P04AtanP0_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6e7bcdc54536765 : q11EdgeS005G023082P04AtanP1 = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanP1_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP1 = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f6e7bcdc54536765
  have hBridge2 : q11EdgeS005G023082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge10 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2035495160090534974225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P04AtanP0 * (q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2035495160090534974225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2035495160090534974225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P04AtanP0 * (q11EdgeS005G023082P04AtanDown ^ 2)) = q11EdgeS005G023082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04AtanDown ^ 2) 0 q11EdgeS005G023082P04AtanP0 q11EdgeS005G023082P04AtanP1 q11EdgeS005G023082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_613332215d8cc37e : q11EdgeS005G023082P04AtanP2 = N3.frac (4143240546751992603699621083557921414350625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanP2_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP2 = N3.frac (4143240546751992603699621083557921414350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_613332215d8cc37e
  have hBridge2 : q11EdgeS005G023082P04AtanP1 = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f6e7bcdc54536765
  have hBridge3 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge10 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2035495160090534974225 : Int) * (2035495160090534974225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4143240546751992603699621083557921414350625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P04AtanP1 * (q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (4143240546751992603699621083557921414350625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4143240546751992603699621083557921414350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4143240546751992603699621083557921414350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P04AtanP1 * (q11EdgeS005G023082P04AtanDown ^ 2)) = q11EdgeS005G023082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04AtanDown ^ 2) 1 q11EdgeS005G023082P04AtanP1 q11EdgeS005G023082P04AtanP2 q11EdgeS005G023082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_295276839dd5656f : q11EdgeS005G023082P04AtanP3 = N3.frac (8433546080004542841294543367259440453013234717017809379487640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanP3_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP3 = N3.frac (8433546080004542841294543367259440453013234717017809379487640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_295276839dd5656f
  have hBridge2 : q11EdgeS005G023082P04AtanP2 = N3.frac (4143240546751992603699621083557921414350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_613332215d8cc37e
  have hBridge3 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge10 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4143240546751992603699621083557921414350625 : Int) * (2035495160090534974225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8433546080004542841294543367259440453013234717017809379487640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P04AtanP2 * (q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (8433546080004542841294543367259440453013234717017809379487640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8433546080004542841294543367259440453013234717017809379487640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8433546080004542841294543367259440453013234717017809379487640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P04AtanP2 * (q11EdgeS005G023082P04AtanDown ^ 2)) = q11EdgeS005G023082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04AtanDown ^ 2) 2 q11EdgeS005G023082P04AtanP2 q11EdgeS005G023082P04AtanP3 q11EdgeS005G023082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c5e0f2e4f3b7751 : q11EdgeS005G023082P04AtanP4 = N3.frac (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanP4_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP4 = N3.frac (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0c5e0f2e4f3b7751
  have hBridge2 : q11EdgeS005G023082P04AtanP3 = N3.frac (8433546080004542841294543367259440453013234717017809379487640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_295276839dd5656f
  have hBridge3 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge10 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8433546080004542841294543367259440453013234717017809379487640625 : Int) * (2035495160090534974225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P04AtanP3 * (q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P04AtanP3 * (q11EdgeS005G023082P04AtanDown ^ 2)) = q11EdgeS005G023082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04AtanDown ^ 2) 3 q11EdgeS005G023082P04AtanP3 q11EdgeS005G023082P04AtanP4 q11EdgeS005G023082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_491f432192ca07db : q11EdgeS005G023082P04AtanP5 = N3.frac (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanP5_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP5 = N3.frac (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_491f432192ca07db
  have hBridge2 : q11EdgeS005G023082P04AtanP4 = N3.frac (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0c5e0f2e4f3b7751
  have hBridge3 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge10 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17166442228249750608446252232486203255804624832735196154438778313044751787690437890625 : Int) * (2035495160090534974225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P04AtanP4 * (q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P04AtanP4 * (q11EdgeS005G023082P04AtanDown ^ 2)) = q11EdgeS005G023082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04AtanDown ^ 2) 4 q11EdgeS005G023082P04AtanP4 q11EdgeS005G023082P04AtanP5 q11EdgeS005G023082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_680d28b4b245910f : q11EdgeS005G023082P04AtanP6 = N3.frac (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanP6_exact : (q11EdgeS005G023082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P04AtanP6 = N3.frac (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_680d28b4b245910f
  have hBridge2 : q11EdgeS005G023082P04AtanP5 = N3.frac (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_491f432192ca07db
  have hBridge3 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45116462185 : Int) * (45116462185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2035495160090534974225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P04AtanDown ^ 2) = (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanDown) := pow_two q11EdgeS005G023082P04AtanDown
  have hBridge10 : (q11EdgeS005G023082P04AtanDown ^ 2) = N3.frac (2035495160090534974225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34942210071576146039368944277563221007132542872080684124878221692607991041157229489017873341706697744140625 : Int) * (2035495160090534974225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P04AtanP5 * (q11EdgeS005G023082P04AtanDown ^ 2)) = N3.frac (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P04AtanP5 * (q11EdgeS005G023082P04AtanDown ^ 2)) = q11EdgeS005G023082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P04AtanDown ^ 2) 5 q11EdgeS005G023082P04AtanP5 q11EdgeS005G023082P04AtanP6 q11EdgeS005G023082P04AtanP5_exact hBridge19
def q11EdgeS005G023082P04AtanSeries : QI := ⟨((309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115 : Rat) / (9009 * 2 ^ 507)), ((309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G023082P04AtanShifted : QI := ⟨((981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G023082P04AtanPositive : QI := ⟨((981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G023082P04AtanValue : QI := ⟨((-599817106749 : Rat) / 1099511627776), ((-599817106747 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_36f0af81f1a87c3b : q11EdgeS005G023082P04AtanSeries.lo = N3.frac (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7ee10c8b478d0fd : q11EdgeS005G023082P04AtanSeries.hi = N3.frac (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanSeries_exact : atser q11EdgeS005G023082P04AtanRatio = q11EdgeS005G023082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P04AtanRatio q11EdgeS005G023082P04AtanDown q11EdgeS005G023082P04AtanUp q11EdgeS005G023082P04AtanH0 q11EdgeS005G023082P04AtanP6 q11EdgeS005G023082P04AtanSeries
    q11EdgeS005G023082P04AtanDown_exact q11EdgeS005G023082P04AtanUp_exact q11EdgeS005G023082P04AtanH0_exact q11EdgeS005G023082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P04AtanDown = N3.frac (45116462185) (549755813888) := by simp only [q11EdgeS005G023082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P04AtanUp = N3.frac (90232924371) (1099511627776) := by simp only [q11EdgeS005G023082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P04AtanH0 = N3.frac (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a78e0f99d0fe8bc9
  have hBridge7 : q11EdgeS005G023082P04AtanP6 = N3.frac (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_680d28b4b245910f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (45116462185 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (45116462185 : Int) * (1743650354070845811147328389839735090372559738422526135972890196401121209718717689540636758087957690165769438957179434257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (78667335263299175849594092763981346415211149000193391965795068731088408149875981126850708317096336032243883274140251779915634071545 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanH0) = N3.frac (78667335263299175849594092763981346415211149000193391965795068731088408149875981126850708317096336032243883274140251779915634071545) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45116462185 : Int) * (71124699483559990922783337318088736159463263954301454975760988054076790023803001765845355026497652481336891044650637129150390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) = N3.frac (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) / (13 : Rat)) = N3.frac (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((78667335263299175849594092763981346415211149000193391965795068731088408149875981126850708317096336032243883274140251779915634071545 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanH0) - ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) / (13 : Rat))) = N3.frac (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((78667335263299175849594092763981346415211149000193391965795068731088408149875981126850708317096336032243883274140251779915634071545 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3208894814669523359646697693059649781412866478090915161504400709139992232195093379058250184610881011165507263061445616573470559810791015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (309084661470271246268542928690717188533226427855446196326524793999662183812648526874017399526651684519418812968054087255250686348647265306296103822970254365 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanH0) + ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) / (13 : Rat))) = N3.frac (309084661470271246268542928690717188533226427855446196326524793999662183812648526874017399526651684519418812968054087255250686348647265306296103822970254365) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((90232924371 : Int) * 549755813888 - (45116462185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P04AtanUp - q11EdgeS005G023082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((309084661470271246268542928690717188533226427855446196326524793999662183812648526874017399526651684519418812968054087255250686348647265306296103822970254365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanH0) + ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P04AtanUp - q11EdgeS005G023082P04AtanDown)) = N3.frac (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P04AtanSeries.lo = N3.frac (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36f0af81f1a87c3b
  have hBridge52 : q11EdgeS005G023082P04AtanSeries.hi = N3.frac (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7ee10c8b478d0fd
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanH0) - ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) / (13 : Rat))) = q11EdgeS005G023082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanH0) + ((q11EdgeS005G023082P04AtanDown * q11EdgeS005G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P04AtanUp - q11EdgeS005G023082P04AtanDown)) = q11EdgeS005G023082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c9627c6e81efac4 : q11EdgeS005G023082P04AtanShifted.lo = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3016822053a09b5 : q11EdgeS005G023082P04AtanShifted.hi = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanShifted_exact : atanS q11EdgeS005G023082P04AtanReduced = q11EdgeS005G023082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P04AtanReduced q11EdgeS005G023082P04AtanRatio q11EdgeS005G023082P04AtanIndex q11EdgeS005G023082P04AtanSeries q11EdgeS005G023082P04AtanShifted
    q11EdgeS005G023082P04AtanIndex_exact q11EdgeS005G023082P04AtanRatio_exact q11EdgeS005G023082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P04AtanSeries.lo = N3.frac (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36f0af81f1a87c3b
  have hBridge9 : q11EdgeS005G023082P04AtanSeries.hi = N3.frac (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7ee10c8b478d0fd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (309084661470266798740329796731340718210223847180849158093586159991248338713265658844783577127228309784662942286972611862184083185022694476100206066622598115 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G023082P04AtanSeries.lo) = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (309084661473704331313684136455916994373461612822302778439228495793862640971982630144894751635009086580270741577450923293150192240452085962167039877941490717 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G023082P04AtanSeries.hi) = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P04AtanShifted.lo = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c9627c6e81efac4
  have hBridge21 : q11EdgeS005G023082P04AtanShifted.hi = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3016822053a09b5
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G023082P04AtanSeries.lo) = q11EdgeS005G023082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G023082P04AtanSeries.hi) = q11EdgeS005G023082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ecfeb758c9f389cc : q11EdgeS005G023082P04AtanPositive.lo = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f33abddf862cfcb : q11EdgeS005G023082P04AtanPositive.hi = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P04AtanPositive_exact : atanP q11EdgeS005G023082P04AtanMagnitude = q11EdgeS005G023082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P04AtanMagnitude q11EdgeS005G023082P04AtanReduced q11EdgeS005G023082P04AtanShifted q11EdgeS005G023082P04AtanPositive
    q11EdgeS005G023082P04AtanReduced_exact q11EdgeS005G023082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P04AtanMagnitude = N3.frac (16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (16212734698159836340909 : Int) * 1 ≤ (1 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P04AtanShifted.lo = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c9627c6e81efac4
  have hBridge10 : q11EdgeS005G023082P04AtanShifted.hi = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3016822053a09b5
  have hBridge11 : q11EdgeS005G023082P04AtanPositive.lo = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecfeb758c9f389cc
  have hBridge12 : q11EdgeS005G023082P04AtanPositive.hi = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f33abddf862cfcb
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P04AtanShifted.lo = q11EdgeS005G023082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P04AtanShifted.hi = q11EdgeS005G023082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P04AtanValue_exact : atanI q11EdgeS005G023082P04AtanArgument = q11EdgeS005G023082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P04AtanArgument q11EdgeS005G023082P04AtanMagnitude q11EdgeS005G023082P04AtanPositive q11EdgeS005G023082P04AtanValue
    q11EdgeS005G023082P04AtanMagnitude_exact q11EdgeS005G023082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P04AtanArgument = N3.frac (-16212734698159836340909) (26710827964350000000000) := by simp only [q11EdgeS005G023082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-16212734698159836340909 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P04AtanPositive.lo = N3.frac (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecfeb758c9f389cc
  have hBridge10 : q11EdgeS005G023082P04AtanPositive.hi = N3.frac (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f33abddf862cfcb
  have hBridge11 : (-q11EdgeS005G023082P04AtanPositive.hi) = N3.frac (-196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-599817106749 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (-196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326446374197892931590622017447504293140800162261859018770831701111762634975032308525485684798173267212783208856892810884109254642705936146451559168115047811763723600658432 rfl
  have hInt14 : (-196382821941065413155562870282123892598261809434539661507047297121006897000044393727747325433219752554087395264295501118599491109495555469523600496737602054332464606148493 : Int) * 1099511627776 < ((-599817106749 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33538684231505775769593143425540638039860582279180662484722155518829032161316727911811437537813922139906465670758418116403907762346328331300353735360152188236276399341567 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P04AtanPositive.hi)) = N3.frac (-599817106749) 1099511627776 := root129_rdn_cert (-599817106749 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P04AtanPositive.lo) = N3.frac (-981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-599817106747 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1634563658640309974514414173456600699992709480200396604665149754887569369907785694031654184880860737393770025909862092889372498237082347288720107652014580526807595599527935 rfl
  have hInt19 : (-981914109703687922512505467433276414918051975025934620418985846161020434274838587888169206498749700772107550526883640931974807529115514794845835893407814351304508290443839 : Int) * 1099511627776 ≤ (-599817106747 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165361633506683562286661630908623955910594242504801801612619528265388965773959488154831426799075209369678346728394052113193313788178975100039456865361419473192404400472064 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P04AtanPositive.lo)) = N3.frac (-599817106747) 1099511627776 := root129_rup_cert (-599817106747 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P04AtanValue.lo = N3.frac (-599817106749) (1099511627776) := by simp only [q11EdgeS005G023082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P04AtanValue.hi = N3.frac (-599817106747) (1099511627776) := by simp only [q11EdgeS005G023082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-599817106749 : Int) * 1099511627776 = (-599817106749 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P04AtanPositive.hi)) = q11EdgeS005G023082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-599817106747 : Int) * 1099511627776 = (-599817106747 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P04AtanPositive.lo)) = q11EdgeS005G023082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P04 : EV := ⟨⟨((36420569117 : Rat) / 549755813888), ((72841138237 : Rat) / 1099511627776)⟩, ⟨((-8353895665 : Rat) / 274877906944), ((-33415582659 : Rat) / 1099511627776)⟩, ⟨((-599817106749 : Rat) / 1099511627776), ((-599817106747 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G023082P04AtU_exact : edge q11EdgeS005G023082P04U q11EdgeS005G023082Y = q11EdgeS005G023082P04 := by
  refine q11Edge082_exact q11EdgeS005G023082P04U q11EdgeS005G023082Y q11EdgeS005G023082P04LogArgument q11EdgeS005G023082P04AtanArgument q11EdgeS005G023082P04LogValue q11EdgeS005G023082P04AtanValue q11EdgeS005G023082P04
    q11EdgeS005G023082P04LogArgument_exact q11EdgeS005G023082P04AtanArgument_exact q11EdgeS005G023082P04LogValue_exact q11EdgeS005G023082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P04U = N3.frac (-16212734698159836340909) (32210325147922502045000) := by simp only [q11EdgeS005G023082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-16212734698159836340909 : Int) * 1 < (0 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P04LogValue.lo = N3.frac (-8353895665) (137438953472) := by simp only [q11EdgeS005G023082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P04LogValue.hi = N3.frac (-33415582659) (549755813888) := by simp only [q11EdgeS005G023082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-8353895665 : Int) * (274877906944 : Int) = (-8353895665 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) = N3.frac (-8353895665) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-33415582659 : Int) * (1099511627776 : Int) = (-33415582659 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) = N3.frac (-33415582659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P04AtanValue.lo = N3.frac (-599817106749) (1099511627776) := by simp only [q11EdgeS005G023082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P04AtanValue.hi = N3.frac (-599817106747) (1099511627776) := by simp only [q11EdgeS005G023082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-33415582659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1132927210435 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1132927210435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7083125406917299641639327760384000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-16212734698159836340909 : Int) * (-1132927210435 : Int) * (7083125406917299641639327760384000 : Int) = (3673569659021791022692434208437083 : Int) * 32210325147922502045000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) - (1 : Rat))) = N3.frac (3673569659021791022692434208437083) (7083125406917299641639327760384000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-599817106749 : Int) * (55336917241541403450307248128 : Int) = (-25033768044447966119372109375 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.lo) = N3.frac (-25033768044447966119372109375) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7083125406917299641639327760384000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7083125406917299641639327760384000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3673569659021791022692434208437083 : Int) * 55336917241541403450307248128 + (-25033768044447966119372109375 : Int) * 7083125406917299641639327760384000) * (7083125406917299641639327760384000 : Int) = (469247349332451359412804208437083 : Int) * 7083125406917299641639327760384000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.lo)) = N3.frac (469247349332451359412804208437083) (7083125406917299641639327760384000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-8353895665 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-283231802609 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) - (1 : Rat)) = N3.frac (-283231802609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-16212734698159836340909 : Int) * (-283231802609 : Int) * (8853906758646624552049159700480000 : Int) = (4591962073781291962040082719631581 : Int) * 32210325147922502045000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) - (1 : Rat))) = N3.frac (4591962073781291962040082719631581) (8853906758646624552049159700480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-599817106747 : Int) * (55336917241541403450307248128 : Int) = (-25033768044364494781983515625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.hi) = N3.frac (-25033768044364494781983515625) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4591962073781291962040082719631581 : Int) * 55336917241541403450307248128 + (-25033768044364494781983515625 : Int) * 8853906758646624552049159700480000) * (8853906758646624552049159700480000 : Int) = (586559186682972796922720219631581 : Int) * 8853906758646624552049159700480000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.hi)) = N3.frac (586559186682972796922720219631581) (8853906758646624552049159700480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7083125406917299641639327760384000 : Nat) := by decide +kernel
  have hInt79 : (72841138234 : Int) * 7083125406917299641639327760384000 ≤ (469247349332451359412804208437083 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (469247349332451359412804208437083 : Int) * 1099511627776 < ((72841138234 : Int)+1) * 7083125406917299641639327760384000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.lo))) = N3.frac (72841138234) 1099511627776 := root129_rdn_cert (72841138234 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8853906758646624552049159700480000 : Nat) := by decide +kernel
  have hInt83 : ((72841138237 : Int)-1) * 8853906758646624552049159700480000 < (586559186682972796922720219631581 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (586559186682972796922720219631581 : Int) * 1099511627776 ≤ (72841138237 : Int) * 8853906758646624552049159700480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.hi))) = N3.frac (72841138237) 1099511627776 := root129_rup_cert (72841138237 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P04.g.lo = N3.frac (36420569117) (549755813888) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72841138234 : Int) * 549755813888 = (36420569117 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.lo))) = q11EdgeS005G023082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P04.g.hi = N3.frac (72841138237) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (72841138237 : Int) * 1099511627776 = (72841138237 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P04AtanValue.hi))) = q11EdgeS005G023082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P04.l.lo = N3.frac (-8353895665) (274877906944) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-8353895665 : Int) * 274877906944 = (-8353895665 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.lo) = q11EdgeS005G023082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P04.l.hi = N3.frac (-33415582659) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-33415582659 : Int) * 1099511627776 = (-33415582659 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P04LogValue.hi) = q11EdgeS005G023082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P04.a.lo = N3.frac (-599817106749) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-599817106749 : Int) * 1099511627776 = (-599817106749 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P04AtanValue.lo = q11EdgeS005G023082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P04.a.hi = N3.frac (-599817106747) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-599817106747 : Int) * 1099511627776 = (-599817106747 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P04AtanValue.hi = q11EdgeS005G023082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P04_exact : edge (q11EdgeS005G023082X - pinnedEdge 4) q11EdgeS005G023082Y = q11EdgeS005G023082P04 := by
  rw [q11EdgeS005G023082P04U_exact]
  exact q11EdgeS005G023082P04AtU_exact

end Li2Lean.P0.Q11Data
end
