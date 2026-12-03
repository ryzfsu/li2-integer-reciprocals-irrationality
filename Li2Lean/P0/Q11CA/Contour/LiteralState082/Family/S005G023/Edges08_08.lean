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

def q11EdgeS005G023082P08U : Rat := ((-32317897272121087363409 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082P08LogArgument : Rat := ((1757914814632473584798115949590073343232101281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082P08AtanArgument : Rat := ((-32317897272121087363409 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082P08U_exact : q11EdgeS005G023082X - pinnedEdge 8 = q11EdgeS005G023082P08U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (40 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (-32317897272121087363409 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 8) = N3.frac (-32317897272121087363409) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P08U = N3.frac (-32317897272121087363409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-32317897272121087363409 : Int) * 32210325147922502045000 = (-32317897272121087363409 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 8) = q11EdgeS005G023082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P08LogArgument_exact : q11EdgeS005G023082P08U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P08LogArgument := by
  have hBridge1 : q11EdgeS005G023082P08U = N3.frac (-32317897272121087363409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-32317897272121087363409 : Int) * (-32317897272121087363409 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (1044446484091371619927193449590073343232101281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08U * q11EdgeS005G023082P08U) = N3.frac (1044446484091371619927193449590073343232101281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08U ^ 2) = (q11EdgeS005G023082P08U * q11EdgeS005G023082P08U) := pow_two q11EdgeS005G023082P08U
  have hBridge8 : (q11EdgeS005G023082P08U ^ 2) = N3.frac (1044446484091371619927193449590073343232101281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1044446484091371619927193449590073343232101281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (1757914814632473584798115949590073343232101281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P08U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (1757914814632473584798115949590073343232101281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P08LogArgument = N3.frac (1757914814632473584798115949590073343232101281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1757914814632473584798115949590073343232101281 : Int) * 1037505046134888753246295861253029182025000000 = (1757914814632473584798115949590073343232101281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P08U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P08AtanArgument_exact : q11EdgeS005G023082P08U / q11EdgeS005G023082Y = q11EdgeS005G023082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P08U = N3.frac (-32317897272121087363409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-32317897272121087363409 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (-32317897272121087363409 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08U / q11EdgeS005G023082Y) = N3.frac (-32317897272121087363409) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P08AtanArgument = N3.frac (-32317897272121087363409) (26710827964350000000000) := by simp only [q11EdgeS005G023082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-32317897272121087363409 : Int) * 26710827964350000000000 = (-32317897272121087363409 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P08U / q11EdgeS005G023082Y) = q11EdgeS005G023082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P08LogK : Int := 1
def q11EdgeS005G023082P08LogDown : Rat := ((465744187589 : Rat) / 549755813888)
def q11EdgeS005G023082P08LogUp : Rat := ((931488375179 : Rat) / 1099511627776)
def q11EdgeS005G023082P08LogY : Rat := ((-84011626299 : Rat) / 1015500001477)
theorem q11EdgeS005G023082P08LogK_exact : logRed q11EdgeS005G023082P08LogArgument = q11EdgeS005G023082P08LogK := by
  have hBridge1 : q11EdgeS005G023082P08LogArgument = N3.frac (1757914814632473584798115949590073343232101281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-75769924532945591239926570892923673069854879 : Int) * 1757914814632473584798115949590073343232101281 + (128382096391974811430874810570063930511605796 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P08LogArgument.num = (1757914814632473584798115949590073343232101281 : Int) ∧ q11EdgeS005G023082P08LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-75769924532945591239926570892923673069854879) (128382096391974811430874810570063930511605796) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1757914814632473584798115949590073343232101281 := by decide +kernel
  have hInt6 : (1757914814632473584798115949590073343232101281 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1757914814632473584798115949590073343232101281 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2075010092269777506492591722506058364050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1757914814632473584798115949590073343232101281 : Int) * 1 * (2075010092269777506492591722506058364050000000 : Int) = (1757914814632473584798115949590073343232101281 : Int) * 1037505046134888753246295861253029182025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P08LogArgument / pow2z (1 : Int)) = N3.frac (1757914814632473584798115949590073343232101281) (2075010092269777506492591722506058364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2075010092269777506492591722506058364050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1757914814632473584798115949590073343232101281 : Int) * 3 ≤ (4 : Int) * 2075010092269777506492591722506058364050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2075010092269777506492591722506058364050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2075010092269777506492591722506058364050000000 ≤ (1757914814632473584798115949590073343232101281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 149 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1757914814632473584798115949590073343232101281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G023082P08LogDown_exact : rdn (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK) = q11EdgeS005G023082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogArgument = N3.frac (1757914814632473584798115949590073343232101281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2075010092269777506492591722506058364050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1757914814632473584798115949590073343232101281 : Int) * 1 * (2075010092269777506492591722506058364050000000 : Int) = (1757914814632473584798115949590073343232101281 : Int) * 1037505046134888753246295861253029182025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK) = N3.frac (1757914814632473584798115949590073343232101281) (2075010092269777506492591722506058364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2075010092269777506492591722506058364050000000 : Nat) := by decide +kernel
  have hInt17 : (931488375178 : Int) * 2075010092269777506492591722506058364050000000 ≤ (1757914814632473584798115949590073343232101281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1757914814632473584798115949590073343232101281 : Int) * 1099511627776 < ((931488375178 : Int)+1) * 2075010092269777506492591722506058364050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK)) = N3.frac (931488375178) 1099511627776 := root129_rdn_cert (931488375178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P08LogDown = N3.frac (465744187589) (549755813888) := by simp only [q11EdgeS005G023082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (931488375178 : Int) * 549755813888 = (465744187589 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK)) = q11EdgeS005G023082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P08LogUp_exact : rup (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK) = q11EdgeS005G023082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogArgument = N3.frac (1757914814632473584798115949590073343232101281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2075010092269777506492591722506058364050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1757914814632473584798115949590073343232101281 : Int) * 1 * (2075010092269777506492591722506058364050000000 : Int) = (1757914814632473584798115949590073343232101281 : Int) * 1037505046134888753246295861253029182025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK) = N3.frac (1757914814632473584798115949590073343232101281) (2075010092269777506492591722506058364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2075010092269777506492591722506058364050000000 : Nat) := by decide +kernel
  have hInt17 : ((931488375179 : Int)-1) * 2075010092269777506492591722506058364050000000 < (1757914814632473584798115949590073343232101281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1757914814632473584798115949590073343232101281 : Int) * 1099511627776 ≤ (931488375179 : Int) * 2075010092269777506492591722506058364050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK)) = N3.frac (931488375179) 1099511627776 := root129_rup_cert (931488375179 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P08LogUp = N3.frac (931488375179) (1099511627776) := by simp only [q11EdgeS005G023082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (931488375179 : Int) * 1099511627776 = (931488375179 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P08LogArgument / pow2z q11EdgeS005G023082P08LogK)) = q11EdgeS005G023082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P08LogY_exact : logCoordinate q11EdgeS005G023082P08LogDown = q11EdgeS005G023082P08LogY := by
  have hBridge1 : q11EdgeS005G023082P08LogDown = N3.frac (465744187589) (549755813888) := by simp only [q11EdgeS005G023082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((465744187589 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-84011626299 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P08LogDown - (1 : Rat)) = N3.frac (-84011626299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((465744187589 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1015500001477 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P08LogDown + (1 : Rat)) = N3.frac (1015500001477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-84011626299 : Int) * 549755813888 * (1015500001477 : Int) = (-84011626299 : Int) * 549755813888 * (1015500001477 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P08LogDown - (1 : Rat)) / (q11EdgeS005G023082P08LogDown + (1 : Rat))) = N3.frac (-84011626299) (1015500001477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P08LogDown = ((q11EdgeS005G023082P08LogDown - (1 : Rat)) / (q11EdgeS005G023082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P08LogDown = N3.frac (-84011626299) (1015500001477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-84011626299 : Int) * 1015500001477 = (-84011626299 : Int) * 1015500001477 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P08LogDown = q11EdgeS005G023082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P08LogH0 : Rat := ((450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588 : Rat) / 449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865)
def q11EdgeS005G023082P08LogH1 : Rat := ((437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569 : Rat) / 1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555)
def q11EdgeS005G023082P08LogH2 : Rat := ((84859321609962788488014042399121679960091652650792638275389870434055640928 : Rat) / 422221456677481662209468591515526248965316224592898175854522368849059072265)
def q11EdgeS005G023082P08LogH3 : Rat := ((11760640902120976177926453828019111684520002932295 : Rat) / 81886147374343982296671897247914339852190295893757)
def q11EdgeS005G023082P08LogH4 : Rat := ((11407164363178282479933428 : Rat) / 102092785046978913215971371)
def q11EdgeS005G023082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P08LogP1 : Rat := ((7057953353402828437401 : Rat) / 1031240252999787002181529)
def q11EdgeS005G023082P08LogP2 : Rat := ((49814705538810231250038547861084931375634801 : Rat) / 1063456459407064705151583081141744673405068777841)
def q11EdgeS005G023082P08LogP3 : Rat := ((351589868006420123273704815470519856776332539944032037251265592201 : Rat) / 1096679108253199122621996341598769477831990193747787469752006152854698889)
def q11EdgeS005G023082P08LogP4 : Rat := ((2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601 : Rat) / 1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281)
def q11EdgeS005G023082P08LogP5 : Rat := ((17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001 : Rat) / 1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649)
def q11EdgeS005G023082P08LogP6 : Rat := ((123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401 : Rat) / 1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321)
theorem q11EdgeS005G023082P08LogH6_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 6 0 = q11EdgeS005G023082P08LogH6 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P08LogH5_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 5 1 = q11EdgeS005G023082P08LogH5 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7057953353402828437401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1031240252999787002181529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH6)) = q11EdgeS005G023082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 5 0 q11EdgeS005G023082P08LogH6 q11EdgeS005G023082P08LogH5 q11EdgeS005G023082P08LogH6_exact hBridge32
theorem q11EdgeS005G023082P08LogH4_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 4 2 = q11EdgeS005G023082P08LogH4 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH4 = N3.frac (11407164363178282479933428) (102092785046978913215971371) := by simp only [q11EdgeS005G023082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11343642782997657023996819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7057953353402828437401 : Int) * (1 : Int) * (11343642782997657023996819 : Int) = (7057953353402828437401 : Int) * 1031240252999787002181529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH5) = N3.frac (7057953353402828437401) (11343642782997657023996819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11343642782997657023996819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102092785046978913215971371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11343642782997657023996819 + (7057953353402828437401 : Int) * 9) * (102092785046978913215971371 : Int) = (11407164363178282479933428 : Int) * 9 * 11343642782997657023996819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH5)) = N3.frac (11407164363178282479933428) (102092785046978913215971371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102092785046978913215971371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102092785046978913215971371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11407164363178282479933428 : Int) * 102092785046978913215971371 = (11407164363178282479933428 : Int) * 102092785046978913215971371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH5)) = q11EdgeS005G023082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 4 1 q11EdgeS005G023082P08LogH5 q11EdgeS005G023082P08LogH4 q11EdgeS005G023082P08LogH5_exact hBridge32
theorem q11EdgeS005G023082P08LogH3_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 3 3 = q11EdgeS005G023082P08LogH3 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH3 = N3.frac (11760640902120976177926453828019111684520002932295) (81886147374343982296671897247914339852190295893757) := by simp only [q11EdgeS005G023082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P08LogH4 = N3.frac (11407164363178282479933428) (102092785046978913215971371) := by simp only [q11EdgeS005G023082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (102092785046978913215971371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11698021053477711756667413892559191407455756556251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7057953353402828437401 : Int) * (11407164363178282479933428 : Int) * (11698021053477711756667413892559191407455756556251 : Int) = (8945692663323488751291419351417182437749482292 : Int) * 1031240252999787002181529 * 102092785046978913215971371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH4) = N3.frac (8945692663323488751291419351417182437749482292) (11698021053477711756667413892559191407455756556251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11698021053477711756667413892559191407455756556251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81886147374343982296671897247914339852190295893757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11698021053477711756667413892559191407455756556251 + (8945692663323488751291419351417182437749482292 : Int) * 7) * (81886147374343982296671897247914339852190295893757 : Int) = (11760640902120976177926453828019111684520002932295 : Int) * 7 * 11698021053477711756667413892559191407455756556251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH4)) = N3.frac (11760640902120976177926453828019111684520002932295) (81886147374343982296671897247914339852190295893757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81886147374343982296671897247914339852190295893757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81886147374343982296671897247914339852190295893757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11760640902120976177926453828019111684520002932295 : Int) * 81886147374343982296671897247914339852190295893757 = (11760640902120976177926453828019111684520002932295 : Int) * 81886147374343982296671897247914339852190295893757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH4)) = q11EdgeS005G023082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 3 2 q11EdgeS005G023082P08LogH4 q11EdgeS005G023082P08LogH3 q11EdgeS005G023082P08LogH4_exact hBridge32
theorem q11EdgeS005G023082P08LogH2_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 2 4 = q11EdgeS005G023082P08LogH2 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH2 = N3.frac (84859321609962788488014042399121679960091652650792638275389870434055640928) (422221456677481662209468591515526248965316224592898175854522368849059072265) := by simp only [q11EdgeS005G023082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P08LogH3 = N3.frac (11760640902120976177926453828019111684520002932295) (81886147374343982296671897247914339852190295893757) := by simp only [q11EdgeS005G023082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81886147374343982296671897247914339852190295893757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84444291335496332441893718303105249793063244918579635170904473769811814453 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7057953353402828437401 : Int) * (11760640902120976177926453828019111684520002932295 : Int) * (84444291335496332441893718303105249793063244918579635170904473769811814453 : Int) = (83006054893291209224064819203286033405681546442600620897079332848765295 : Int) * 1031240252999787002181529 * 81886147374343982296671897247914339852190295893757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH3) = N3.frac (83006054893291209224064819203286033405681546442600620897079332848765295) (84444291335496332441893718303105249793063244918579635170904473769811814453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84444291335496332441893718303105249793063244918579635170904473769811814453 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (422221456677481662209468591515526248965316224592898175854522368849059072265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84444291335496332441893718303105249793063244918579635170904473769811814453 + (83006054893291209224064819203286033405681546442600620897079332848765295 : Int) * 5) * (422221456677481662209468591515526248965316224592898175854522368849059072265 : Int) = (84859321609962788488014042399121679960091652650792638275389870434055640928 : Int) * 5 * 84444291335496332441893718303105249793063244918579635170904473769811814453 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH3)) = N3.frac (84859321609962788488014042399121679960091652650792638275389870434055640928) (422221456677481662209468591515526248965316224592898175854522368849059072265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422221456677481662209468591515526248965316224592898175854522368849059072265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (422221456677481662209468591515526248965316224592898175854522368849059072265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84859321609962788488014042399121679960091652650792638275389870434055640928 : Int) * 422221456677481662209468591515526248965316224592898175854522368849059072265 = (84859321609962788488014042399121679960091652650792638275389870434055640928 : Int) * 422221456677481662209468591515526248965316224592898175854522368849059072265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH3)) = q11EdgeS005G023082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 2 3 q11EdgeS005G023082P08LogH3 q11EdgeS005G023082P08LogH2 q11EdgeS005G023082P08LogH3_exact hBridge32
theorem q11EdgeS005G023082P08LogH1_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 1 5 = q11EdgeS005G023082P08LogH1 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH1 = N3.frac (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569) (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555) := by simp only [q11EdgeS005G023082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P08LogH2 = N3.frac (84859321609962788488014042399121679960091652650792638275389870434055640928) (422221456677481662209468591515526248965316224592898175854522368849059072265) := by simp only [q11EdgeS005G023082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (422221456677481662209468591515526248965316224592898175854522368849059072265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (435411761806024796490568977880144218679300691563429986894675189654526547903679362255526543859193185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7057953353402828437401 : Int) * (84859321609962788488014042399121679960091652650792638275389870434055640928 : Int) * (435411761806024796490568977880144218679300691563429986894675189654526547903679362255526543859193185 : Int) = (598933133524525969137258732542348393446705333527158975901566531412828101297356115034115781548128 : Int) * 1031240252999787002181529 * 422221456677481662209468591515526248965316224592898175854522368849059072265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH2) = N3.frac (598933133524525969137258732542348393446705333527158975901566531412828101297356115034115781548128) (435411761806024796490568977880144218679300691563429986894675189654526547903679362255526543859193185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (435411761806024796490568977880144218679300691563429986894675189654526547903679362255526543859193185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 435411761806024796490568977880144218679300691563429986894675189654526547903679362255526543859193185 + (598933133524525969137258732542348393446705333527158975901566531412828101297356115034115781548128 : Int) * 3) * (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 : Int) = (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569 : Int) * 3 * 435411761806024796490568977880144218679300691563429986894675189654526547903679362255526543859193185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH2)) = N3.frac (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569) (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569 : Int) * 1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 = (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569 : Int) * 1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH2)) = q11EdgeS005G023082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 1 4 q11EdgeS005G023082P08LogH2 q11EdgeS005G023082P08LogH1 q11EdgeS005G023082P08LogH2_exact hBridge32
theorem q11EdgeS005G023082P08LogH0_exact : hsum (q11EdgeS005G023082P08LogY ^ 2) 0 6 = q11EdgeS005G023082P08LogH0 := by
  have hBridge1 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge8 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P08LogH0 = N3.frac (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588) (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865) := by simp only [q11EdgeS005G023082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P08LogH1 = N3.frac (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569) (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555) := by simp only [q11EdgeS005G023082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7057953353402828437401 : Int) * (437208561206598374397980754077771263859640807564011463822379889248765032207571430600628891203837569 : Int) * (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) = (1028599210234845587945257036653999821926673272057107481305249605005969914525889742762633641150246342574151992898296172723 : Int) * 1031240252999787002181529 * 1306235285418074389471706933640432656037902074690289960684025568963579643711038086766579631577579555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH1) = N3.frac (1028599210234845587945257036653999821926673272057107481305249605005969914525889742762633641150246342574151992898296172723) (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 + (1028599210234845587945257036653999821926673272057107481305249605005969914525889742762633641150246342574151992898296172723 : Int) * 1) * (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) = (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588 : Int) * 1 * 449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH1)) = N3.frac (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588) (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588 : Int) * 449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 = (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588 : Int) * 449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P08LogY ^ 2) * q11EdgeS005G023082P08LogH1)) = q11EdgeS005G023082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 0 5 q11EdgeS005G023082P08LogH1 q11EdgeS005G023082P08LogH0 q11EdgeS005G023082P08LogH1_exact hBridge32
theorem q11EdgeS005G023082P08LogP0_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P08LogP0 := by
  have hBridge1 : q11EdgeS005G023082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P08LogP1_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P08LogP1 := by
  have hBridge1 : q11EdgeS005G023082P08LogP1 = N3.frac (7057953353402828437401) (1031240252999787002181529) := by simp only [q11EdgeS005G023082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge10 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7057953353402828437401 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1 * 1031240252999787002181529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogP0 * (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7057953353402828437401 : Int) * 1031240252999787002181529 = (7057953353402828437401 : Int) * 1031240252999787002181529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P08LogP0 * (q11EdgeS005G023082P08LogY ^ 2)) = q11EdgeS005G023082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 0 q11EdgeS005G023082P08LogP0 q11EdgeS005G023082P08LogP1 q11EdgeS005G023082P08LogP0_exact hBridge19
theorem q11EdgeS005G023082P08LogP2_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P08LogP2 := by
  have hBridge1 : q11EdgeS005G023082P08LogP2 = N3.frac (49814705538810231250038547861084931375634801) (1063456459407064705151583081141744673405068777841) := by simp only [q11EdgeS005G023082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P08LogP1 = N3.frac (7057953353402828437401) (1031240252999787002181529) := by simp only [q11EdgeS005G023082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge10 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge9.trans hBridge8
  have hInt11 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1063456459407064705151583081141744673405068777841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7057953353402828437401 : Int) * (7057953353402828437401 : Int) * (1063456459407064705151583081141744673405068777841 : Int) = (49814705538810231250038547861084931375634801 : Int) * 1031240252999787002181529 * 1031240252999787002181529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogP1 * (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (49814705538810231250038547861084931375634801) (1063456459407064705151583081141744673405068777841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1063456459407064705151583081141744673405068777841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1063456459407064705151583081141744673405068777841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49814705538810231250038547861084931375634801 : Int) * 1063456459407064705151583081141744673405068777841 = (49814705538810231250038547861084931375634801 : Int) * 1063456459407064705151583081141744673405068777841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P08LogP1 * (q11EdgeS005G023082P08LogY ^ 2)) = q11EdgeS005G023082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 1 q11EdgeS005G023082P08LogP1 q11EdgeS005G023082P08LogP2 q11EdgeS005G023082P08LogP1_exact hBridge19
theorem q11EdgeS005G023082P08LogP3_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P08LogP3 := by
  have hBridge1 : q11EdgeS005G023082P08LogP3 = N3.frac (351589868006420123273704815470519856776332539944032037251265592201) (1096679108253199122621996341598769477831990193747787469752006152854698889) := by simp only [q11EdgeS005G023082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P08LogP2 = N3.frac (49814705538810231250038547861084931375634801) (1063456459407064705151583081141744673405068777841) := by simp only [q11EdgeS005G023082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge10 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge9.trans hBridge8
  have hInt11 : (1063456459407064705151583081141744673405068777841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1096679108253199122621996341598769477831990193747787469752006152854698889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49814705538810231250038547861084931375634801 : Int) * (7057953353402828437401 : Int) * (1096679108253199122621996341598769477831990193747787469752006152854698889 : Int) = (351589868006420123273704815470519856776332539944032037251265592201 : Int) * 1063456459407064705151583081141744673405068777841 * 1031240252999787002181529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogP2 * (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (351589868006420123273704815470519856776332539944032037251265592201) (1096679108253199122621996341598769477831990193747787469752006152854698889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1096679108253199122621996341598769477831990193747787469752006152854698889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1096679108253199122621996341598769477831990193747787469752006152854698889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351589868006420123273704815470519856776332539944032037251265592201 : Int) * 1096679108253199122621996341598769477831990193747787469752006152854698889 = (351589868006420123273704815470519856776332539944032037251265592201 : Int) * 1096679108253199122621996341598769477831990193747787469752006152854698889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P08LogP2 * (q11EdgeS005G023082P08LogY ^ 2)) = q11EdgeS005G023082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 2 q11EdgeS005G023082P08LogP2 q11EdgeS005G023082P08LogP3 q11EdgeS005G023082P08LogP2_exact hBridge19
theorem q11EdgeS005G023082P08LogP4_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P08LogP4 := by
  have hBridge1 : q11EdgeS005G023082P08LogP4 = N3.frac (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601) (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281) := by simp only [q11EdgeS005G023082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P08LogP3 = N3.frac (351589868006420123273704815470519856776332539944032037251265592201) (1096679108253199122621996341598769477831990193747787469752006152854698889) := by simp only [q11EdgeS005G023082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge10 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge9.trans hBridge8
  have hInt11 : (1096679108253199122621996341598769477831990193747787469752006152854698889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (351589868006420123273704815470519856776332539944032037251265592201 : Int) * (7057953353402828437401 : Int) * (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 : Int) = (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601 : Int) * 1096679108253199122621996341598769477831990193747787469752006152854698889 * 1031240252999787002181529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogP3 * (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601) (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601 : Int) * 1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 = (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601 : Int) * 1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P08LogP3 * (q11EdgeS005G023082P08LogY ^ 2)) = q11EdgeS005G023082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 3 q11EdgeS005G023082P08LogP3 q11EdgeS005G023082P08LogP4 q11EdgeS005G023082P08LogP3_exact hBridge19
theorem q11EdgeS005G023082P08LogP5_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P08LogP5 := by
  have hBridge1 : q11EdgeS005G023082P08LogP5 = N3.frac (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001) (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649) := by simp only [q11EdgeS005G023082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P08LogP4 = N3.frac (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601) (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281) := by simp only [q11EdgeS005G023082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge10 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge9.trans hBridge8
  have hInt11 : (1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2481504887918370731721368300376670199235714585827339707882194731529988541668965722309601 : Int) * (7057953353402828437401 : Int) * (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 : Int) = (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001 : Int) * 1130939641054609861014464877610764204361819978086831134791364128972796228321245096767601412621281 * 1031240252999787002181529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogP4 * (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001) (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001 : Int) * 1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 = (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001 : Int) * 1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P08LogP4 * (q11EdgeS005G023082P08LogY ^ 2)) = q11EdgeS005G023082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 4 q11EdgeS005G023082P08LogP4 q11EdgeS005G023082P08LogP5 q11EdgeS005G023082P08LogP4_exact hBridge19
theorem q11EdgeS005G023082P08LogP6_exact : (q11EdgeS005G023082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P08LogP6 := by
  have hBridge1 : q11EdgeS005G023082P08LogP6 = N3.frac (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401) (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321) := by simp only [q11EdgeS005G023082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P08LogP5 = N3.frac (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001) (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649) := by simp only [q11EdgeS005G023082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge10 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge9.trans hBridge8
  have hInt11 : (1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17514345745168974632652995782892562371033239054464724821397627989712001754416676826029059520575960855569787001 : Int) * (7057953353402828437401 : Int) * (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 : Int) = (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401 : Int) * 1166270481568644172212484589356764428099520394956521951732427726521107090702245150182893520922533207229533409221290518649 * 1031240252999787002181529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P08LogP5 * (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401) (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401 : Int) * 1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 = (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401 : Int) * 1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P08LogP5 * (q11EdgeS005G023082P08LogY ^ 2)) = q11EdgeS005G023082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08LogY ^ 2) 5 q11EdgeS005G023082P08LogP5 q11EdgeS005G023082P08LogP6 q11EdgeS005G023082P08LogP5_exact hBridge19
def q11EdgeS005G023082P08LogPositive : QI := ⟨((579782932615 : Rat) / 1099511627776), ((579782932617 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082P08LogPositive_exact : logPos q11EdgeS005G023082P08LogArgument q11EdgeS005G023082P08LogK = q11EdgeS005G023082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P08LogArgument q11EdgeS005G023082P08LogK q11EdgeS005G023082P08LogDown q11EdgeS005G023082P08LogUp q11EdgeS005G023082P08LogY q11EdgeS005G023082P08LogH0 q11EdgeS005G023082P08LogP6 q11EdgeS005G023082P08LogPositive
    q11EdgeS005G023082P08LogDown_exact q11EdgeS005G023082P08LogUp_exact q11EdgeS005G023082P08LogY_exact q11EdgeS005G023082P08LogH0_exact q11EdgeS005G023082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P08LogDown = N3.frac (465744187589) (549755813888) := by simp only [q11EdgeS005G023082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P08LogUp = N3.frac (931488375179) (1099511627776) := by simp only [q11EdgeS005G023082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P08LogY = N3.frac (-84011626299) (1015500001477) := by simp only [q11EdgeS005G023082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P08LogH0 = N3.frac (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588) (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865) := by simp only [q11EdgeS005G023082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P08LogP6 = N3.frac (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401) (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321) := by simp only [q11EdgeS005G023082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (465744187589 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1015500001477 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-84011626299 : Int) * 1 < (0 : Int) * 1015500001477 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P08LogY) = N3.frac (84011626299) (1015500001477) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-84011626299) (1015500001477))
  have hInt18 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-84011626299 : Int) * (450042734614162851889751823939008304640242025330318058898289924315632199834890272563176639196325531125944514543095145852588 : Int) * (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) = (-37808822038985081465689916180617607858093560668965572798974204771761885696460091080247848680488456214905543259203480124168522798011812 : Int) * 1015500001477 * 449014135403928006301806566902354304818315352058260951416984674710626229920364382820414005555175284783370362550196849679865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0) = N3.frac (-37808822038985081465689916180617607858093560668965572798974204771761885696460091080247848680488456214905543259203480124168522798011812) (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-37808822038985081465689916180617607858093560668965572798974204771761885696460091080247848680488456214905543259203480124168522798011812 : Int) * (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) = (-75617644077970162931379832361235215716187121337931145597948409543523771392920182160495697360976912429811086518406960248337045596023624 : Int) * 1 * 455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) = N3.frac (-75617644077970162931379832361235215716187121337931145597948409543523771392920182160495697360976912429811086518406960248337045596023624) (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1221346996785852419759828639346757801970315107387288573680484268008963972981773094223814371358374215653397553345268849046860926479226943250553692984521292117 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84011626299 : Int) * (123615435284771924588732425867338434907679733206698105447547426448513537578910653334136638794770169782256763408177084698119232024401 : Int) * (1221346996785852419759828639346757801970315107387288573680484268008963972981773094223814371358374215653397553345268849046860926479226943250553692984521292117 : Int) = (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * 1015500001477 * 1202705066479032039951056933864152349239746024185311369727995445515228655791019566342174763043803141937666482228789221856168632001640446857834321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) = N3.frac (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899) (1221346996785852419759828639346757801970315107387288573680484268008963972981773094223814371358374215653397553345268849046860926479226943250553692984521292117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1015500001477 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-84011626299 : Int) * (-84011626299 : Int) * (1031240252999787002181529 : Int) = (7057953353402828437401 : Int) * 1015500001477 * 1015500001477 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) = N3.frac (7057953353402828437401) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P08LogY ^ 2) = (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogY) := pow_two q11EdgeS005G023082P08LogY
  have hBridge39 : (q11EdgeS005G023082P08LogY ^ 2) = N3.frac (7057953353402828437401) (1031240252999787002181529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1031240252999787002181529 - (7057953353402828437401 : Int) * 1) * (1031240252999787002181529 : Int) = (1024182299646384173744128 : Int) * 1 * 1031240252999787002181529 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2)) = N3.frac (1024182299646384173744128) (1031240252999787002181529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1221346996785852419759828639346757801970315107387288573680484268008963972981773094223814371358374215653397553345268849046860926479226943250553692984521292117 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1031240252999787002181529 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1212987926136158762897639101820031121456252017259617866168917784019615467387331822884252466240577768656246860570641740259282115746846826097941965116585017344 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1024182299646384173744128 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * 1031240252999787002181529 * (1212987926136158762897639101820031121456252017259617866168917784019615467387331822884252466240577768656246860570641740259282115746846826097941965116585017344 : Int) = (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * 1221346996785852419759828639346757801970315107387288573680484268008963972981773094223814371358374215653397553345268849046860926479226943250553692984521292117 * (1024182299646384173744128 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))) = N3.frac (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899) (1212987926136158762897639101820031121456252017259617866168917784019615467387331822884252466240577768656246860570641740259282115746846826097941965116585017344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1212987926136158762897639101820031121456252017259617866168917784019615467387331822884252466240577768656246860570641740259282115746846826097941965116585017344 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * (606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 : Int) = (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * 1 * 1212987926136158762897639101820031121456252017259617866168917784019615467387331822884252466240577768656246860570641740259282115746846826097941965116585017344 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2)))) = N3.frac (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899) (606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G023082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G023082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((931488375179 : Int) * 549755813888 - (465744187589 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P08LogUp - q11EdgeS005G023082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (931488375178 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (465744187589 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (931488375178 : Int) = (1 : Int) * 1099511627776 * (465744187589 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P08LogUp - q11EdgeS005G023082P08LogDown) / q11EdgeS005G023082P08LogDown) = N3.frac (1) (931488375178) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-75617644077970162931379832361235215716187121337931145597948409543523771392920182160495697360976912429811086518406960248337045596023624 : Int) * 606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 - (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * 455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605) * (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) = (-38723126302812630832636000747611724206895272919934006228597214337183158429115445139158150576320016197758259130732762780275121892742407783274930533764018571051 : Int) * 455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 * 606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) = N3.frac (-38723126302812630832636000747611724206895272919934006228597214337183158429115445139158150576320016197758259130732762780275121892742407783274930533764018571051) (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-38723126302812630832636000747611724206895272919934006228597214337183158429115445139158150576320016197758259130732762780275121892742407783274930533764018571051 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720) * (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 : Int) = (11742292614000806358532368434229406608928451317545714173916863872435739380107899363188657544032329070435179459239449984320296813187766452539548390850078502385452487707274949 : Int) * 233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogK : Rat) * L2.lo)) = N3.frac (11742292614000806358532368434229406608928451317545714173916863872435739380107899363188657544032329070435179459239449984320296813187766452539548390850078502385452487707274949) (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-75617644077970162931379832361235215716187121337931145597948409543523771392920182160495697360976912429811086518406960248337045596023624 : Int) * 606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 + (10385133753932477573995597828070557543223526311337142158570650536871708083121935031417425678230177259339737408313030840473664148978850061321899 : Int) * 455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605) * (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) = (-38723126302804634279645472739879747596567658590625724113337484737721059028202053923934146686345824779986021894243071182470720858995243061880216819216800708821 : Int) * 455973855165882768391086233997109095857776548231815771153999362411527301031724972346508616067031987902506498794762926336543654477160605 * 606493963068079381448819550910015560728126008629808933084458892009807733693665911442126233120288884328123430285320870129641057873423413048970982558292508672 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) = N3.frac (-38723126302804634279645472739879747596567658590625724113337484737721059028202053923934146686345824779986021894243071182470720858995243061880216819216800708821) (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (931488375178 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-38723126302804634279645472739879747596567658590625724113337484737721059028202053923934146686345824779986021894243071182470720858995243061880216819216800708821 : Int) * 931488375178 + (1 : Int) * 233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720) * (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) = (-38723126302553960001787103825292911383712185064193304357570263571154217755733271658162318742064895642604886210169198152230596675355087914916283535707735226581 : Int) * 233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 * 931488375178 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogUp - q11EdgeS005G023082P08LogDown) / q11EdgeS005G023082P08LogDown)) = N3.frac (-38723126302553960001787103825292911383712185064193304357570263571154217755733271658162318742064895642604886210169198152230596675355087914916283535707735226581) (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38723126302553960001787103825292911383712185064193304357570263571154217755733271658162318742064895642604886210169198152230596675355087914916283535707735226581 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720) * (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 : Int) = (11742292614025475131333042595959221461170051676779671260661866550291366164682378481003637842239343338457582367594674197778439354886905895303693174379126597944940195635450171 : Int) * 233500175781210561857795527100355990880328513322476439237516673423775977472061375905218599751311220466327520659848534999911807281268014023853828284942615838720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogUp - q11EdgeS005G023082P08LogDown) / q11EdgeS005G023082P08LogDown)) + ((q11EdgeS005G023082P08LogK : Rat) * L2.hi)) = N3.frac (11742292614025475131333042595959221461170051676779671260661866550291366164682378481003637842239343338457582367594674197778439354886905895303693174379126597944940195635450171) (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (579782932615 : Int) * 22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 ≤ (11742292614000806358532368434229406608928451317545714173916863872435739380107899363188657544032329070435179459239449984320296813187766452539548390850078502385452487707274949 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11742292614000806358532368434229406608928451317545714173916863872435739380107899363188657544032329070435179459239449984320296813187766452539548390850078502385452487707274949 : Int) * 1099511627776 < ((579782932615 : Int)+1) * 22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogK : Rat) * L2.lo))) = N3.frac (579782932615) 1099511627776 := root129_rdn_cert (579782932615 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((579782932617 : Int)-1) * 22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 < (11742292614025475131333042595959221461170051676779671260661866550291366164682378481003637842239343338457582367594674197778439354886905895303693174379126597944940195635450171 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (11742292614025475131333042595959221461170051676779671260661866550291366164682378481003637842239343338457582367594674197778439354886905895303693174379126597944940195635450171 : Int) * 1099511627776 ≤ (579782932617 : Int) * 22268312051888519464282562933002089584381915409324306415321032850625608203130853262445316290980455443032028261170247554770642021300126459489233807081472000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogUp - q11EdgeS005G023082P08LogDown) / q11EdgeS005G023082P08LogDown)) + ((q11EdgeS005G023082P08LogK : Rat) * L2.hi))) = N3.frac (579782932617) 1099511627776 := root129_rup_cert (579782932617 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P08LogPositive.lo = N3.frac (579782932615) (1099511627776) := by simp only [q11EdgeS005G023082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P08LogPositive.hi = N3.frac (579782932617) (1099511627776) := by simp only [q11EdgeS005G023082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (579782932615 : Int) * 1099511627776 = (579782932615 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogK : Rat) * L2.lo))) = q11EdgeS005G023082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (579782932617 : Int) * 1099511627776 = (579782932617 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P08LogY * q11EdgeS005G023082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P08LogY) * q11EdgeS005G023082P08LogP6) / ((1 : Rat) - (q11EdgeS005G023082P08LogY ^ 2))))) + ((q11EdgeS005G023082P08LogUp - q11EdgeS005G023082P08LogDown) / q11EdgeS005G023082P08LogDown)) + ((q11EdgeS005G023082P08LogK : Rat) * L2.hi))) = q11EdgeS005G023082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P08LogValue : QI := ⟨((579782932615 : Rat) / 1099511627776), ((579782932617 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082P08LogValue_exact : logI q11EdgeS005G023082P08LogArgument = q11EdgeS005G023082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P08LogArgument q11EdgeS005G023082P08LogK q11EdgeS005G023082P08LogPositive q11EdgeS005G023082P08LogValue q11EdgeS005G023082P08LogK_exact q11EdgeS005G023082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P08LogArgument = N3.frac (1757914814632473584798115949590073343232101281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (1757914814632473584798115949590073343232101281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P08LogPositive.lo = N3.frac (579782932615) (1099511627776) := by simp only [q11EdgeS005G023082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P08LogPositive.hi = N3.frac (579782932617) (1099511627776) := by simp only [q11EdgeS005G023082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P08LogValue.lo = N3.frac (579782932615) (1099511627776) := by simp only [q11EdgeS005G023082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P08LogValue.hi = N3.frac (579782932617) (1099511627776) := by simp only [q11EdgeS005G023082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (579782932615 : Int) * 1099511627776 = (579782932615 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P08LogPositive.lo = q11EdgeS005G023082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (579782932617 : Int) * 1099511627776 = (579782932617 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P08LogPositive.hi = q11EdgeS005G023082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P08AtanMagnitude : Rat := ((32317897272121087363409 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082P08AtanReduced : Rat := ((26710827964350000000000 : Rat) / 32317897272121087363409)
def q11EdgeS005G023082P08AtanRatio : Rat := ((9889620041036737909773 : Rat) / 209404072981534349453636)
def q11EdgeS005G023082P08AtanDown : Rat := ((51927128611 : Rat) / 1099511627776)
def q11EdgeS005G023082P08AtanUp : Rat := ((12981782153 : Rat) / 274877906944)
def q11EdgeS005G023082P08AtanIndex : Nat := 3
theorem q11EdgeS005G023082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P08AtanArgument = q11EdgeS005G023082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P08AtanArgument = N3.frac (-32317897272121087363409) (26710827964350000000000) := by simp only [q11EdgeS005G023082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-32317897272121087363409 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P08AtanArgument) = N3.frac (32317897272121087363409) (26710827964350000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-32317897272121087363409) (26710827964350000000000))
  have hBridge8 : q11EdgeS005G023082P08AtanMagnitude = N3.frac (32317897272121087363409) (26710827964350000000000) := by simp only [q11EdgeS005G023082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32317897272121087363409 : Int) * 26710827964350000000000 = (32317897272121087363409 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P08AtanArgument) = q11EdgeS005G023082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P08AtanMagnitude = q11EdgeS005G023082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P08AtanMagnitude = N3.frac (32317897272121087363409) (26710827964350000000000) := by simp only [q11EdgeS005G023082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 26710827964350000000000 < (32317897272121087363409 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 26710827964350000000000 * (32317897272121087363409 : Int) = (26710827964350000000000 : Int) * 1 * (32317897272121087363409 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082P08AtanMagnitude) = N3.frac (26710827964350000000000) (32317897272121087363409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082P08AtanReduced = N3.frac (26710827964350000000000) (32317897272121087363409) := by simp only [q11EdgeS005G023082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (26710827964350000000000 : Int) * 32317897272121087363409 = (26710827964350000000000 : Int) * 32317897272121087363409 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082P08AtanMagnitude) = q11EdgeS005G023082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082P08AtanIndex_exact : atIdx q11EdgeS005G023082P08AtanReduced = q11EdgeS005G023082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P08AtanReduced = N3.frac (26710827964350000000000) (32317897272121087363409) := by simp only [q11EdgeS005G023082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (32317897272121087363409 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 32317897272121087363409 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (32317897272121087363409 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 32317897272121087363409 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (32317897272121087363409 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 32317897272121087363409 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G023082P08AtanIndex]
theorem q11EdgeS005G023082P08AtanRatio_exact : (q11EdgeS005G023082P08AtanReduced - (q11EdgeS005G023082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P08AtanReduced * ((q11EdgeS005G023082P08AtanIndex : Rat) / 4)) = q11EdgeS005G023082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P08AtanReduced = N3.frac (26710827964350000000000) (32317897272121087363409) := by simp only [q11EdgeS005G023082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G023082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G023082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129271589088484349453636 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26710827964350000000000 : Int) * 4 - (3 : Int) * 32317897272121087363409) * (129271589088484349453636 : Int) = (9889620041036737909773 : Int) * 32317897272121087363409 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P08AtanReduced - ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (9889620041036737909773) (129271589088484349453636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26710827964350000000000 : Int) * (3 : Int) * (32317897272121087363409 : Int) = (20033120973262500000000 : Int) * 32317897272121087363409 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P08AtanReduced * ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (20033120973262500000000) (32317897272121087363409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 32317897272121087363409 + (20033120973262500000000 : Int) * 1) * (32317897272121087363409 : Int) = (52351018245383587363409 : Int) * 1 * 32317897272121087363409 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P08AtanReduced * ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (52351018245383587363409) (32317897272121087363409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129271589088484349453636 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (32317897272121087363409 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (209404072981534349453636 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52351018245383587363409 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9889620041036737909773 : Int) * 32317897272121087363409 * (209404072981534349453636 : Int) = (9889620041036737909773 : Int) * 129271589088484349453636 * (52351018245383587363409 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P08AtanReduced - ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P08AtanReduced * ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9889620041036737909773) (209404072981534349453636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P08AtanRatio = N3.frac (9889620041036737909773) (209404072981534349453636) := by simp only [q11EdgeS005G023082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (209404072981534349453636 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (209404072981534349453636 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9889620041036737909773 : Int) * 209404072981534349453636 = (9889620041036737909773 : Int) * 209404072981534349453636 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P08AtanReduced - ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P08AtanReduced * ((q11EdgeS005G023082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P08AtanDown_exact : rdn q11EdgeS005G023082P08AtanRatio = q11EdgeS005G023082P08AtanDown := by
  have hBridge1 : q11EdgeS005G023082P08AtanRatio = N3.frac (9889620041036737909773) (209404072981534349453636) := by simp only [q11EdgeS005G023082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (209404072981534349453636 : Nat) := by decide +kernel
  have hInt3 : (51927128611 : Int) * 209404072981534349453636 ≤ (9889620041036737909773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9889620041036737909773 : Int) * 1099511627776 < ((51927128611 : Int)+1) * 209404072981534349453636 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P08AtanRatio) = N3.frac (51927128611) 1099511627776 := root129_rdn_cert (51927128611 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (51927128611 : Int) * 1099511627776 = (51927128611 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P08AtanRatio) = q11EdgeS005G023082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P08AtanUp_exact : rup q11EdgeS005G023082P08AtanRatio = q11EdgeS005G023082P08AtanUp := by
  have hBridge1 : q11EdgeS005G023082P08AtanRatio = N3.frac (9889620041036737909773) (209404072981534349453636) := by simp only [q11EdgeS005G023082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (209404072981534349453636 : Nat) := by decide +kernel
  have hInt3 : ((51927128612 : Int)-1) * 209404072981534349453636 < (9889620041036737909773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9889620041036737909773 : Int) * 1099511627776 ≤ (51927128612 : Int) * 209404072981534349453636 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P08AtanRatio) = N3.frac (51927128612) 1099511627776 := root129_rup_cert (51927128612 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P08AtanUp = N3.frac (12981782153) (274877906944) := by simp only [q11EdgeS005G023082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (51927128612 : Int) * 274877906944 = (12981782153 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P08AtanRatio) = q11EdgeS005G023082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P08AtanH0 : Rat := ((8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G023082P08AtanH1 : Rat := ((2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G023082P08AtanH2 : Rat := ((1222477681924414120922999018310786484828473762352256000402726387045600005693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G023082P08AtanH3 : Rat := ((144438117103154426620098718245041305261305136060015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G023082P08AtanH4 : Rat := ((13273916175588870908664047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P08AtanP1 : Rat := ((2696426685783334789321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082P08AtanP2 : Rat := ((7270716871804498884041608253930575455641041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082P08AtanP3 : Rat := ((19604954997908780362970130444645372606587258728283953432736123161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082P08AtanP4 : Rat := ((52863323829942597859451206050075967099842062219282591226050264100864277065908243563681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082P08AtanP5 : Rat := ((142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082P08AtanP6 : Rat := ((384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082P08AtanH6_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 6 0 = q11EdgeS005G023082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P08AtanH5_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 5 1 = q11EdgeS005G023082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2696426685783334789321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH6)) = q11EdgeS005G023082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P08AtanDown ^ 2) 5 0 q11EdgeS005G023082P08AtanH6 q11EdgeS005G023082P08AtanH5 q11EdgeS005G023082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_62f37f3a688976e7 : q11EdgeS005G023082P08AtanH4 = N3.frac (13273916175588870908664047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanH4_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 4 2 = q11EdgeS005G023082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH4 = N3.frac (13273916175588870908664047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f37f3a688976e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2696426685783334789321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2696426685783334789321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH5) = N3.frac (-2696426685783334789321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2696426685783334789321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273916175588870908664047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH5)) = N3.frac (13273916175588870908664047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273916175588870908664047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273916175588870908664047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH5)) = q11EdgeS005G023082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P08AtanDown ^ 2) 4 1 q11EdgeS005G023082P08AtanH5 q11EdgeS005G023082P08AtanH4 q11EdgeS005G023082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d37a3d24ec267cb1 : q11EdgeS005G023082P08AtanH3 = N3.frac (144438117103154426620098718245041305261305136060015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanH3_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 3 3 = q11EdgeS005G023082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH3 = N3.frac (144438117103154426620098718245041305261305136060015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d37a3d24ec267cb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P08AtanH4 = N3.frac (13273916175588870908664047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f37f3a688976e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2696426685783334789321 : Int) * (13273916175588870908664047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-35792141800708897438011456267244812090312242087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH4) = N3.frac (-35792141800708897438011456267244812090312242087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-35792141800708897438011456267244812090312242087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144438117103154426620098718245041305261305136060015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH4)) = N3.frac (144438117103154426620098718245041305261305136060015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144438117103154426620098718245041305261305136060015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144438117103154426620098718245041305261305136060015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH4)) = q11EdgeS005G023082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P08AtanDown ^ 2) 3 2 q11EdgeS005G023082P08AtanH4 q11EdgeS005G023082P08AtanH3 q11EdgeS005G023082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1804e1a75eabd754 : q11EdgeS005G023082P08AtanH2 = N3.frac (1222477681924414120922999018310786484828473762352256000402726387045600005693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanH2_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 2 4 = q11EdgeS005G023082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH2 = N3.frac (1222477681924414120922999018310786484828473762352256000402726387045600005693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1804e1a75eabd754
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P08AtanH3 = N3.frac (144438117103154426620098718245041305261305136060015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d37a3d24ec267cb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2696426685783334789321 : Int) * (144438117103154426620098718245041305261305136060015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-389466793401243895645229940811209327994515636509587515109342090037099815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH3) = N3.frac (-389466793401243895645229940811209327994515636509587515109342090037099815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-389466793401243895645229940811209327994515636509587515109342090037099815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222477681924414120922999018310786484828473762352256000402726387045600005693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH3)) = N3.frac (1222477681924414120922999018310786484828473762352256000402726387045600005693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222477681924414120922999018310786484828473762352256000402726387045600005693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222477681924414120922999018310786484828473762352256000402726387045600005693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH3)) = q11EdgeS005G023082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P08AtanDown ^ 2) 2 3 q11EdgeS005G023082P08AtanH3 q11EdgeS005G023082P08AtanH2 q11EdgeS005G023082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d981502fbd5b4a8 : q11EdgeS005G023082P08AtanH1 = N3.frac (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanH1_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 1 5 = q11EdgeS005G023082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH1 = N3.frac (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d981502fbd5b4a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P08AtanH2 = N3.frac (1222477681924414120922999018310786484828473762352256000402726387045600005693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1804e1a75eabd754
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2696426685783334789321 : Int) * (1222477681924414120922999018310786484828473762352256000402726387045600005693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3296321444315541686067476768461583155100814053023898106891462852247921932737129701784562555604453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH2) = N3.frac (-3296321444315541686067476768461583155100814053023898106891462852247921932737129701784562555604453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3296321444315541686067476768461583155100814053023898106891462852247921932737129701784562555604453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH2)) = N3.frac (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH2)) = q11EdgeS005G023082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P08AtanDown ^ 2) 1 4 q11EdgeS005G023082P08AtanH2 q11EdgeS005G023082P08AtanH1 q11EdgeS005G023082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ccdfdd7d7161572 : q11EdgeS005G023082P08AtanH0 = N3.frac (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanH0_exact : hsum (-q11EdgeS005G023082P08AtanDown ^ 2) 0 6 = q11EdgeS005G023082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge8 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (-2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P08AtanH0 = N3.frac (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ccdfdd7d7161572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P08AtanH1 = N3.frac (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d981502fbd5b4a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2696426685783334789321 : Int) * (2463768705044335603480182593857371109211022909268910051181941594182415861343902705574736647856140827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6643371683879396368821120834666100769382526575255751616034769257742812432013568825344052932926054391309216336034151708467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH1) = N3.frac (-6643371683879396368821120834666100769382526575255751616034769257742812432013568825344052932926054391309216336034151708467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6643371683879396368821120834666100769382526575255751616034769257742812432013568825344052932926054391309216336034151708467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH1)) = N3.frac (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P08AtanDown ^ 2)) * q11EdgeS005G023082P08AtanH1)) = q11EdgeS005G023082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P08AtanDown ^ 2) 0 5 q11EdgeS005G023082P08AtanH1 q11EdgeS005G023082P08AtanH0 q11EdgeS005G023082P08AtanH1_exact hBridge33
theorem q11EdgeS005G023082P08AtanP0_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a860a069ff82b6d4 : q11EdgeS005G023082P08AtanP1 = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanP1_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP1 = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a860a069ff82b6d4
  have hBridge2 : q11EdgeS005G023082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge10 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2696426685783334789321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P08AtanP0 * (q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2696426685783334789321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2696426685783334789321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P08AtanP0 * (q11EdgeS005G023082P08AtanDown ^ 2)) = q11EdgeS005G023082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08AtanDown ^ 2) 0 q11EdgeS005G023082P08AtanP0 q11EdgeS005G023082P08AtanP1 q11EdgeS005G023082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c091757e693eef3e : q11EdgeS005G023082P08AtanP2 = N3.frac (7270716871804498884041608253930575455641041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanP2_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP2 = N3.frac (7270716871804498884041608253930575455641041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c091757e693eef3e
  have hBridge2 : q11EdgeS005G023082P08AtanP1 = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a860a069ff82b6d4
  have hBridge3 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge10 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2696426685783334789321 : Int) * (2696426685783334789321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7270716871804498884041608253930575455641041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P08AtanP1 * (q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (7270716871804498884041608253930575455641041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7270716871804498884041608253930575455641041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7270716871804498884041608253930575455641041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P08AtanP1 * (q11EdgeS005G023082P08AtanDown ^ 2)) = q11EdgeS005G023082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08AtanDown ^ 2) 1 q11EdgeS005G023082P08AtanP1 q11EdgeS005G023082P08AtanP2 q11EdgeS005G023082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bfc83342f10f4c1 : q11EdgeS005G023082P08AtanP3 = N3.frac (19604954997908780362970130444645372606587258728283953432736123161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanP3_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP3 = N3.frac (19604954997908780362970130444645372606587258728283953432736123161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bfc83342f10f4c1
  have hBridge2 : q11EdgeS005G023082P08AtanP2 = N3.frac (7270716871804498884041608253930575455641041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c091757e693eef3e
  have hBridge3 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge10 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7270716871804498884041608253930575455641041 : Int) * (2696426685783334789321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19604954997908780362970130444645372606587258728283953432736123161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P08AtanP2 * (q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (19604954997908780362970130444645372606587258728283953432736123161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19604954997908780362970130444645372606587258728283953432736123161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19604954997908780362970130444645372606587258728283953432736123161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P08AtanP2 * (q11EdgeS005G023082P08AtanDown ^ 2)) = q11EdgeS005G023082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08AtanDown ^ 2) 2 q11EdgeS005G023082P08AtanP2 q11EdgeS005G023082P08AtanP3 q11EdgeS005G023082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68d4a0ce67a4e276 : q11EdgeS005G023082P08AtanP4 = N3.frac (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanP4_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP4 = N3.frac (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68d4a0ce67a4e276
  have hBridge2 : q11EdgeS005G023082P08AtanP3 = N3.frac (19604954997908780362970130444645372606587258728283953432736123161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bfc83342f10f4c1
  have hBridge3 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge10 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19604954997908780362970130444645372606587258728283953432736123161 : Int) * (2696426685783334789321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P08AtanP3 * (q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P08AtanP3 * (q11EdgeS005G023082P08AtanDown ^ 2)) = q11EdgeS005G023082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08AtanDown ^ 2) 3 q11EdgeS005G023082P08AtanP3 q11EdgeS005G023082P08AtanP4 q11EdgeS005G023082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_912b3aecbedda0a3 : q11EdgeS005G023082P08AtanP5 = N3.frac (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanP5_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP5 = N3.frac (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_912b3aecbedda0a3
  have hBridge2 : q11EdgeS005G023082P08AtanP4 = N3.frac (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68d4a0ce67a4e276
  have hBridge3 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge10 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52863323829942597859451206050075967099842062219282591226050264100864277065908243563681 : Int) * (2696426685783334789321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P08AtanP4 * (q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P08AtanP4 * (q11EdgeS005G023082P08AtanDown ^ 2)) = q11EdgeS005G023082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08AtanDown ^ 2) 4 q11EdgeS005G023082P08AtanP4 q11EdgeS005G023082P08AtanP5 q11EdgeS005G023082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0cd25c316e93421 : q11EdgeS005G023082P08AtanP6 = N3.frac (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanP6_exact : (q11EdgeS005G023082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P08AtanP6 = N3.frac (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0cd25c316e93421
  have hBridge2 : q11EdgeS005G023082P08AtanP5 = N3.frac (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_912b3aecbedda0a3
  have hBridge3 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51927128611 : Int) * (51927128611 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2696426685783334789321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P08AtanDown ^ 2) = (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanDown) := pow_two q11EdgeS005G023082P08AtanDown
  have hBridge10 : (q11EdgeS005G023082P08AtanDown ^ 2) = N3.frac (2696426685783334789321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142542077074263303521583995174614920025111814117704009718784701574689014960155419676027151230958210382250601 : Int) * (2696426685783334789321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P08AtanP5 * (q11EdgeS005G023082P08AtanDown ^ 2)) = N3.frac (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P08AtanP5 * (q11EdgeS005G023082P08AtanDown ^ 2)) = q11EdgeS005G023082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P08AtanDown ^ 2) 5 q11EdgeS005G023082P08AtanP5 q11EdgeS005G023082P08AtanP6 q11EdgeS005G023082P08AtanP5_exact hBridge19
def q11EdgeS005G023082P08AtanSeries : QI := ⟨((7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149 : Rat) / (45045 * 2 ^ 520)), ((7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G023082P08AtanShifted : QI := ⟨((10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082P08AtanPositive : QI := ⟨((12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082P08AtanValue : QI := ⟨((-967683301021 : Rat) / 1099511627776), ((-967683301019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e14c3f053d2e4391 : q11EdgeS005G023082P08AtanSeries.lo = N3.frac (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42abe4ed5a16cfeb : q11EdgeS005G023082P08AtanSeries.hi = N3.frac (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanSeries_exact : atser q11EdgeS005G023082P08AtanRatio = q11EdgeS005G023082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P08AtanRatio q11EdgeS005G023082P08AtanDown q11EdgeS005G023082P08AtanUp q11EdgeS005G023082P08AtanH0 q11EdgeS005G023082P08AtanP6 q11EdgeS005G023082P08AtanSeries
    q11EdgeS005G023082P08AtanDown_exact q11EdgeS005G023082P08AtanUp_exact q11EdgeS005G023082P08AtanH0_exact q11EdgeS005G023082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P08AtanDown = N3.frac (51927128611) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P08AtanUp = N3.frac (12981782153) (274877906944) := by simp only [q11EdgeS005G023082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P08AtanH0 = N3.frac (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ccdfdd7d7161572
  have hBridge7 : q11EdgeS005G023082P08AtanP6 = N3.frac (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0cd25c316e93421
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51927128611 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51927128611 : Int) * (8940852455887258866788938810155770043783048045578003720342199901155601197856341170566377096182751531534095274549535912839373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (464272795368832895291999342187167984007263436844321189018845891197978390924111885465894551185806455937828187453061106436373407955600903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanH0) = N3.frac (464272795368832895291999342187167984007263436844321189018845891197978390924111885465894551185806455937828187453061106436373407955600903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51927128611 : Int) * (384354260470028466246199346993104381191164824680911049678590199045054131179094161841720028245023383178323026436423154412160631921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) = N3.frac (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) / (13 : Rat)) = N3.frac (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((464272795368832895291999342187167984007263436844321189018845891197978390924111885465894551185806455937828187453061106436373407955600903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanH0) - ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) / (13 : Rat))) = N3.frac (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((464272795368832895291999342187167984007263436844321189018845891197978390924111885465894551185806455937828187453061106436373407955600903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19958413115612961477597465881255147332261185228104935113311163478976615253193687616434244532133881839003113741066898153978577236152798991731 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7296527805658537230080157794469497283626446764328106470433028125316756340441663102752426270972571076869854324114203382644165036033672253808829076742429594947979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanH0) + ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) / (13 : Rat))) = N3.frac (7296527805658537230080157794469497283626446764328106470433028125316756340441663102752426270972571076869854324114203382644165036033672253808829076742429594947979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((12981782153 : Int) * 1099511627776 - (51927128611 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P08AtanUp - q11EdgeS005G023082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7296527805658537230080157794469497283626446764328106470433028125316756340441663102752426270972571076869854324114203382644165036033672253808829076742429594947979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanH0) + ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P08AtanUp - q11EdgeS005G023082P08AtanDown)) = N3.frac (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P08AtanSeries.lo = N3.frac (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14c3f053d2e4391
  have hBridge52 : q11EdgeS005G023082P08AtanSeries.hi = N3.frac (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42abe4ed5a16cfeb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanH0) - ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) / (13 : Rat))) = q11EdgeS005G023082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanH0) + ((q11EdgeS005G023082P08AtanDown * q11EdgeS005G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P08AtanUp - q11EdgeS005G023082P08AtanDown)) = q11EdgeS005G023082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3d1d52efbd9973b : q11EdgeS005G023082P08AtanShifted.lo = N3.frac (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7d333f681811bb9 : q11EdgeS005G023082P08AtanShifted.hi = N3.frac (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanShifted_exact : atanS q11EdgeS005G023082P08AtanReduced = q11EdgeS005G023082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P08AtanReduced q11EdgeS005G023082P08AtanRatio q11EdgeS005G023082P08AtanIndex q11EdgeS005G023082P08AtanSeries q11EdgeS005G023082P08AtanShifted
    q11EdgeS005G023082P08AtanIndex_exact q11EdgeS005G023082P08AtanRatio_exact q11EdgeS005G023082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P08AtanSeries.lo = N3.frac (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14c3f053d2e4391
  have hBridge9 : q11EdgeS005G023082P08AtanSeries.hi = N3.frac (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42abe4ed5a16cfeb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7296527805658537091768354903271674243876008207229935457863014494549556005195300193444482566340315894980539716426402238352586810440068046737288830203532582252149 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G023082P08AtanSeries.lo) = N3.frac (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7296527805799156393529141664532081330842479940570552073769371750807207065687987972727562613330890265282349319955097786756528797361997707873302617554051435925899 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G023082P08AtanSeries.hi) = N3.frac (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P08AtanShifted.lo = N3.frac (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d1d52efbd9973b
  have hBridge21 : q11EdgeS005G023082P08AtanShifted.hi = N3.frac (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7d333f681811bb9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G023082P08AtanSeries.lo) = q11EdgeS005G023082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G023082P08AtanSeries.hi) = q11EdgeS005G023082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_248b661fea5b0003 : q11EdgeS005G023082P08AtanPositive.lo = N3.frac (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fa5d6b06601f356 : q11EdgeS005G023082P08AtanPositive.hi = N3.frac (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P08AtanPositive_exact : atanP q11EdgeS005G023082P08AtanMagnitude = q11EdgeS005G023082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P08AtanMagnitude q11EdgeS005G023082P08AtanReduced q11EdgeS005G023082P08AtanShifted q11EdgeS005G023082P08AtanPositive
    q11EdgeS005G023082P08AtanReduced_exact q11EdgeS005G023082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P08AtanMagnitude = N3.frac (32317897272121087363409) (26710827964350000000000) := by simp only [q11EdgeS005G023082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 26710827964350000000000 < (32317897272121087363409 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G023082P08AtanShifted.lo = N3.frac (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d1d52efbd9973b
  have hBridge24 : q11EdgeS005G023082P08AtanShifted.hi = N3.frac (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7d333f681811bb9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10184267239545203945509834403181559999429290454368967642385537354815446282567940361315595403770356437469605365398466831202943781377180455180538601456661180794836369389538545051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082P08AtanShifted.hi) = N3.frac (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10184267239531793443847065165037572463545181758948900113218141943056534324200041936924555894632378066923670692753327789434066929046472496123574216679092127928471060766016107109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082P08AtanShifted.lo) = N3.frac (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082P08AtanPositive.lo = N3.frac (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_248b661fea5b0003
  have hBridge46 : q11EdgeS005G023082P08AtanPositive.hi = N3.frac (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fa5d6b06601f356
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082P08AtanShifted.hi) = q11EdgeS005G023082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082P08AtanShifted.lo) = q11EdgeS005G023082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082P08AtanValue_exact : atanI q11EdgeS005G023082P08AtanArgument = q11EdgeS005G023082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P08AtanArgument q11EdgeS005G023082P08AtanMagnitude q11EdgeS005G023082P08AtanPositive q11EdgeS005G023082P08AtanValue
    q11EdgeS005G023082P08AtanMagnitude_exact q11EdgeS005G023082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P08AtanArgument = N3.frac (-32317897272121087363409) (26710827964350000000000) := by simp only [q11EdgeS005G023082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-32317897272121087363409 : Int) * 1 < (0 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P08AtanPositive.lo = N3.frac (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_248b661fea5b0003
  have hBridge10 : q11EdgeS005G023082P08AtanPositive.hi = N3.frac (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fa5d6b06601f356
  have hBridge11 : (-q11EdgeS005G023082P08AtanPositive.hi) = N3.frac (-12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-967683301021 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9984230596799695461510925875831458182526160216411108840685054234792190669077461385900246181223987913668191673441052742771877734610981733385887395372889323222387123960848318464 rfl
  have hInt14 : (-12977105738928703486199628402794166848651623119929826046575439704098087756705797145521995226497033567225364583898935481355593131756522570982834650960077519980057450728761626011 : Int) * 1099511627776 < ((-967683301021 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4760757396468475591963487113528462198633703879989876503542431732796844016827395146571443949658047362217977395211541597089141397499959019622830957153454868777612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P08AtanPositive.hi)) = N3.frac (-967683301021) 1099511627776 := root129_rdn_cert (-967683301021 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P08AtanPositive.lo) = N3.frac (-12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-967683301019 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9984245197117112805670949959343383625086562343809613343296560782172510756910206622994049278591153419416455498062375652129525624031680134208410343983019643056981350771029180415 rfl
  have hInt19 : (-12977105738915292984463134224683838457500142359562958915502244971857170871616761291293010543929530914017071460599386263207285434082551640226565170521953763348648550342607467109 : Int) * 1099511627776 ≤ (-967683301019 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4760742796151058247803463030016536756073301752591372000930925185416523928994649909477640852290881856469713570590218687731493508079260618800308008543324548943018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P08AtanPositive.lo)) = N3.frac (-967683301019) 1099511627776 := root129_rup_cert (-967683301019 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P08AtanValue.lo = N3.frac (-967683301021) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P08AtanValue.hi = N3.frac (-967683301019) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-967683301021 : Int) * 1099511627776 = (-967683301021 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P08AtanPositive.hi)) = q11EdgeS005G023082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-967683301019 : Int) * 1099511627776 = (-967683301019 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P08AtanPositive.lo)) = q11EdgeS005G023082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P08 : EV := ⟨⟨((9860162191 : Rat) / 1099511627776), ((9860162195 : Rat) / 1099511627776)⟩, ⟨((579782932615 : Rat) / 2199023255552), ((579782932617 : Rat) / 2199023255552)⟩, ⟨((-967683301021 : Rat) / 1099511627776), ((-967683301019 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G023082P08AtU_exact : edge q11EdgeS005G023082P08U q11EdgeS005G023082Y = q11EdgeS005G023082P08 := by
  refine q11Edge082_exact q11EdgeS005G023082P08U q11EdgeS005G023082Y q11EdgeS005G023082P08LogArgument q11EdgeS005G023082P08AtanArgument q11EdgeS005G023082P08LogValue q11EdgeS005G023082P08AtanValue q11EdgeS005G023082P08
    q11EdgeS005G023082P08LogArgument_exact q11EdgeS005G023082P08AtanArgument_exact q11EdgeS005G023082P08LogValue_exact q11EdgeS005G023082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P08U = N3.frac (-32317897272121087363409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-32317897272121087363409 : Int) * 1 < (0 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P08LogValue.lo = N3.frac (579782932615) (1099511627776) := by simp only [q11EdgeS005G023082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P08LogValue.hi = N3.frac (579782932617) (1099511627776) := by simp only [q11EdgeS005G023082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (579782932615 : Int) * (2199023255552 : Int) = (579782932615 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) = N3.frac (579782932615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (579782932617 : Int) * (2199023255552 : Int) = (579782932617 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) = N3.frac (579782932617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P08AtanValue.lo = N3.frac (-967683301021) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P08AtanValue.hi = N3.frac (-967683301019) (1099511627776) := by simp only [q11EdgeS005G023082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((579782932617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1619240322935 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1619240322935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14166250813834599283278655520768000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-32317897272121087363409 : Int) * (-1619240322935 : Int) * (14166250813834599283278655520768000 : Int) = (10466088483097901014949947372497083 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) - (1 : Rat))) = N3.frac (10466088483097901014949947372497083) (14166250813834599283278655520768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-967683301021 : Int) * (55336917241541403450307248128 : Int) = (-40386909652416008916564609375 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.lo) = N3.frac (-40386909652416008916564609375) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14166250813834599283278655520768000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14166250813834599283278655520768000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10466088483097901014949947372497083 : Int) * 55336917241541403450307248128 + (-40386909652416008916564609375 : Int) * 14166250813834599283278655520768000) * (14166250813834599283278655520768000 : Int) = (127039612079402732309407372497083 : Int) * 14166250813834599283278655520768000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.lo)) = N3.frac (127039612079402732309407372497083) (14166250813834599283278655520768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((579782932615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1619240322937 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1619240322937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-32317897272121087363409 : Int) * (-1619240322937 : Int) * (70831254069172996416393277603840000 : Int) = (52330442415554140869293979037212233 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) - (1 : Rat))) = N3.frac (52330442415554140869293979037212233) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-967683301019 : Int) * (55336917241541403450307248128 : Int) = (-40386909652332537579176015625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.hi) = N3.frac (-40386909652332537579176015625) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((52330442415554140869293979037212233 : Int) * 55336917241541403450307248128 + (-40386909652332537579176015625 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (635198060568492767948679037212233 : Int) * 70831254069172996416393277603840000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.hi)) = N3.frac (635198060568492767948679037212233) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14166250813834599283278655520768000 : Nat) := by decide +kernel
  have hInt79 : (9860162191 : Int) * 14166250813834599283278655520768000 ≤ (127039612079402732309407372497083 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (127039612079402732309407372497083 : Int) * 1099511627776 < ((9860162191 : Int)+1) * 14166250813834599283278655520768000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.lo))) = N3.frac (9860162191) 1099511627776 := root129_rdn_cert (9860162191 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((9860162195 : Int)-1) * 70831254069172996416393277603840000 < (635198060568492767948679037212233 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (635198060568492767948679037212233 : Int) * 1099511627776 ≤ (9860162195 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.hi))) = N3.frac (9860162195) 1099511627776 := root129_rup_cert (9860162195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P08.g.lo = N3.frac (9860162191) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (9860162191 : Int) * 1099511627776 = (9860162191 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.lo))) = q11EdgeS005G023082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P08.g.hi = N3.frac (9860162195) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9860162195 : Int) * 1099511627776 = (9860162195 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P08AtanValue.hi))) = q11EdgeS005G023082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P08.l.lo = N3.frac (579782932615) (2199023255552) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (579782932615 : Int) * 2199023255552 = (579782932615 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.lo) = q11EdgeS005G023082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P08.l.hi = N3.frac (579782932617) (2199023255552) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (579782932617 : Int) * 2199023255552 = (579782932617 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P08LogValue.hi) = q11EdgeS005G023082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P08.a.lo = N3.frac (-967683301021) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-967683301021 : Int) * 1099511627776 = (-967683301021 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P08AtanValue.lo = q11EdgeS005G023082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P08.a.hi = N3.frac (-967683301019) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-967683301019 : Int) * 1099511627776 = (-967683301019 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P08AtanValue.hi = q11EdgeS005G023082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P08_exact : edge (q11EdgeS005G023082X - pinnedEdge 8) q11EdgeS005G023082Y = q11EdgeS005G023082P08 := by
  rw [q11EdgeS005G023082P08U_exact]
  exact q11EdgeS005G023082P08AtU_exact

end Li2Lean.P0.Q11Data
end
